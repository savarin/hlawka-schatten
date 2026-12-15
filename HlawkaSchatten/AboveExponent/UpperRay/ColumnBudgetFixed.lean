module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnBudgetFixedRules
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! Original Q5 column and later negative-entry fixed comparisons, own exact integer fences. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

private theorem column_power_000 : (153 / 200 : ℝ) ^ (17 / 4 : ℝ) ≤ (64060613727 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 153) (b := 200) (c := 64060613727) (d := 200000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_001 : (27 / 50 : ℝ) ^ (17 / 4 : ℝ) ≤ (18222731993 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 27) (b := 50) (c := 18222731993) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_002 : (56 / 125 : ℝ) ^ (17 / 4 : ℝ) ≤ (6591155461 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 56) (b := 125) (c := 6591155461) (d := 200000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_003 : (113 / 200 : ℝ) ^ (13 / 4 : ℝ) ≤ (78185723579 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 113) (b := 200) (c := 78185723579) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_004 : (5 / 8 : ℝ) ^ (13 / 4 : ℝ) ≤ (6783597603 / 31250000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 5) (b := 8) (c := 6783597603) (d := 31250000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_005 : (56 / 125 : ℝ) ^ (13 / 4 : ℝ) ≤ (2298812591 / 31250000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 56) (b := 125) (c := 2298812591) (d := 31250000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_006 : (919501580361 / 1000000000000 : ℝ) ≤ (7 / 10 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 7) (b := 10) (c := 919501580361) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem column_power_007 : (80498419639 / 570000000000 : ℝ) ^ (13 / 4 : ℝ) ≤ (1726694957 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 80498419639) (b := 570000000000) (c := 1726694957) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_seven_break_power : entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ) ≤ (1726694957 / 1000000000000 : ℝ) := by
  exact entry_column_break_power_upper (by norm_num) column_power_006 (by norm_num) column_power_007

private theorem column_power_008 : (1 / 2 : ℝ) ^ (13 / 17 : ℝ) ≤ (117714669391 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 117714669391) (d := 200000000000)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_565_high_left :
    (0 / 1 : ℝ) * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + (2 - (0 / 1 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (27 / 50 : ℝ) (1 / 2 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (27 / 50 : ℝ)) (X := (1 / 2 : ℝ))
    (ell := (0 / 1 : ℝ)) (c := (113 / 200 : ℝ)) (loss := entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (18222731993 / 250000000000 : ℝ)) (XU := (117714669391 / 200000000000 : ℝ)) (CU := (78185723579 / 500000000000 : ℝ)) (LU := (13191364719 / 1000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_001 column_power_008 column_power_003 original_column_half_break_power (by norm_num)

private theorem column_power_009 : (1 / 1 : ℝ) ^ (13 / 17 : ℝ) ≤ (1 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 1) (c := 1) (d := 1)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_565_high_right :
    (639 / 1000 : ℝ) * (1 / 1 : ℝ) ^ (13 / 17 : ℝ) + (2 - (639 / 1000 : ℝ)) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (27 / 50 : ℝ) (1 / 1 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (27 / 50 : ℝ)) (X := (1 / 1 : ℝ))
    (ell := (639 / 1000 : ℝ)) (c := (113 / 200 : ℝ)) (loss := entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (18222731993 / 250000000000 : ℝ)) (XU := (1 / 1 : ℝ)) (CU := (78185723579 / 500000000000 : ℝ)) (LU := (13191364719 / 1000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_001 column_power_009 column_power_003 original_column_half_break_power (by norm_num)

private theorem column_power_010 : (0 / 1 : ℝ) ^ (13 / 17 : ℝ) ≤ (0 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 0) (b := 1) (c := 0) (d := 1)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_625_low_left :
    (0 / 1 : ℝ) * (0 / 1 : ℝ) ^ (13 / 17 : ℝ) + (2 - (0 / 1 : ℝ)) * (5 / 8 : ℝ) ^ (13 / 4 : ℝ) +
      (56 / 125 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56 / 125 : ℝ) (0 / 1 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (56 / 125 : ℝ)) (X := (0 / 1 : ℝ))
    (ell := (0 / 1 : ℝ)) (c := (5 / 8 : ℝ)) (loss := (56 / 125 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (6591155461 / 200000000000 : ℝ)) (XU := (0 / 1 : ℝ)) (CU := (6783597603 / 31250000000 : ℝ)) (LU := (2298812591 / 31250000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_002 column_power_010 column_power_004 column_power_005 (by norm_num)

private theorem column_power_011 : (7 / 10 : ℝ) ^ (13 / 17 : ℝ) ≤ (190320499429 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 7) (b := 10) (c := 190320499429) (d := 250000000000)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_625_low_right :
    (639 / 1000 : ℝ) * (7 / 10 : ℝ) ^ (13 / 17 : ℝ) + (2 - (639 / 1000 : ℝ)) * (5 / 8 : ℝ) ^ (13 / 4 : ℝ) +
      (56 / 125 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56 / 125 : ℝ) (7 / 10 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (56 / 125 : ℝ)) (X := (7 / 10 : ℝ))
    (ell := (639 / 1000 : ℝ)) (c := (5 / 8 : ℝ)) (loss := (56 / 125 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (6591155461 / 200000000000 : ℝ)) (XU := (190320499429 / 250000000000 : ℝ)) (CU := (6783597603 / 31250000000 : ℝ)) (LU := (2298812591 / 31250000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_002 column_power_011 column_power_004 column_power_005 (by norm_num)

private theorem column_power_012 : (7 / 10 : ℝ) ^ (13 / 17 : ℝ) ≤ (190320499429 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 7) (b := 10) (c := 190320499429) (d := 250000000000)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_625_high_left :
    (0 / 1 : ℝ) * (7 / 10 : ℝ) ^ (13 / 17 : ℝ) + (2 - (0 / 1 : ℝ)) * (5 / 8 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56 / 125 : ℝ) (7 / 10 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (56 / 125 : ℝ)) (X := (7 / 10 : ℝ))
    (ell := (0 / 1 : ℝ)) (c := (5 / 8 : ℝ)) (loss := entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (6591155461 / 200000000000 : ℝ)) (XU := (190320499429 / 250000000000 : ℝ)) (CU := (6783597603 / 31250000000 : ℝ)) (LU := (1726694957 / 1000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_002 column_power_012 column_power_004 original_column_seven_break_power (by norm_num)

private theorem column_power_013 : (1 / 1 : ℝ) ^ (13 / 17 : ℝ) ≤ (1 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 1) (c := 1) (d := 1)
    (m := 13) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_column_budget_625_high_right :
    (639 / 1000 : ℝ) * (1 / 1 : ℝ) ^ (13 / 17 : ℝ) + (2 - (639 / 1000 : ℝ)) * (5 / 8 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56 / 125 : ℝ) (1 / 1 : ℝ) := by
  exact column_budget_payment_of_fences (rho := (153 / 200 : ℝ)) (g := (56 / 125 : ℝ)) (X := (1 / 1 : ℝ))
    (ell := (639 / 1000 : ℝ)) (c := (5 / 8 : ℝ)) (loss := entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ))
    (RU := (64060613727 / 200000000000 : ℝ)) (GU := (6591155461 / 200000000000 : ℝ)) (XU := (1 / 1 : ℝ)) (CU := (6783597603 / 31250000000 : ℝ)) (LU := (1726694957 / 1000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) column_power_000 column_power_002 column_power_013 column_power_004 original_column_seven_break_power (by norm_num)

end HlawkaSchatten.AboveExponent.UpperRay
