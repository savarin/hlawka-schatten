module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.Linarith

/-! Original Q5 theta fixed comparisons; every rational power decided by the Lean kernel. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

private theorem entry_theta_power_000 : (2011965256113 / 1000000000000 : ℝ) ≤ (31 / 25 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 31) (b := 25) (c := 2011965256113) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_001 : (124 / 119 : ℝ) ^ (13 / 4 : ℝ) ≤ (1143122708541 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 124) (b := 119) (c := 1143122708541) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_ratio_fixed :
    2 < (1361 / 1000 : ℝ) * (31 / 25 : ℝ) ^ (13 / 4 : ℝ) -
      (639 / 1000 : ℝ) * (124 / 119 : ℝ) ^ (13 / 4 : ℝ) := by
  nlinarith only [entry_theta_power_000, entry_theta_power_001]

private theorem entry_theta_power_002 : (29 / 50 : ℝ) ^ (13 / 4 : ℝ) ≤ (85135557327 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 29) (b := 50) (c := 85135557327) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_003 : (0 / 1 : ℝ) ^ (13 / 4 : ℝ) ≤ (0 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 0) (b := 1) (c := 0) (d := 1)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_004 : (0 / 1 : ℝ) ^ (13 / 4 : ℝ) ≤ (0 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 0) (b := 1) (c := 0) (d := 1)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_0_0 :
    (0 / 1 : ℝ) * (0 / 1 : ℝ) ^ (13 / 4 : ℝ) + (0 / 1 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (0 / 1 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_003, entry_theta_power_004, entry_theta_power_002]

private theorem entry_theta_power_005 : (35 / 54 : ℝ) ^ (13 / 4 : ℝ) ≤ (9772404073 / 40000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 35) (b := 54) (c := 9772404073) (d := 40000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_006 : (50 / 81 : ℝ) ^ (13 / 4 : ℝ) ≤ (208485666681 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 50) (b := 81) (c := 208485666681) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_0_1 :
    (0 / 1 : ℝ) * (35 / 54 : ℝ) ^ (13 / 4 : ℝ) + (50 / 81 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (0 / 1 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_005, entry_theta_power_006, entry_theta_power_002]

private theorem entry_theta_power_007 : (6067 / 10000 : ℝ) ^ (13 / 4 : ℝ) ≤ (12318150359 / 62500000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 6067) (b := 10000) (c := 12318150359) (d := 62500000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_008 : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (149702671043 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 149702671043) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_0_2 :
    (0 / 1 : ℝ) * (6067 / 10000 : ℝ) ^ (13 / 4 : ℝ) + (69 / 100 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (0 / 1 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_007, entry_theta_power_008, entry_theta_power_002]

private theorem entry_theta_power_009 : (0 / 1 : ℝ) ^ (13 / 4 : ℝ) ≤ (0 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 0) (b := 1) (c := 0) (d := 1)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_010 : (0 / 1 : ℝ) ^ (13 / 4 : ℝ) ≤ (0 / 1 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 0) (b := 1) (c := 0) (d := 1)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_1_0 :
    (639 / 1000 : ℝ) * (0 / 1 : ℝ) ^ (13 / 4 : ℝ) + (0 / 1 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (639 / 1000 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_009, entry_theta_power_010, entry_theta_power_002]

private theorem entry_theta_power_011 : (35 / 54 : ℝ) ^ (13 / 4 : ℝ) ≤ (9772404073 / 40000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 35) (b := 54) (c := 9772404073) (d := 40000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_012 : (50 / 81 : ℝ) ^ (13 / 4 : ℝ) ≤ (208485666681 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 50) (b := 81) (c := 208485666681) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_1_1 :
    (639 / 1000 : ℝ) * (35 / 54 : ℝ) ^ (13 / 4 : ℝ) + (50 / 81 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (639 / 1000 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_011, entry_theta_power_012, entry_theta_power_002]

private theorem entry_theta_power_013 : (6067 / 10000 : ℝ) ^ (13 / 4 : ℝ) ≤ (12318150359 / 62500000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 6067) (b := 10000) (c := 12318150359) (d := 62500000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_014 : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (149702671043 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 149702671043) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_other_input_1_2 :
    (639 / 1000 : ℝ) * (6067 / 10000 : ℝ) ^ (13 / 4 : ℝ) + (69 / 100 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - (639 / 1000 : ℝ)) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  nlinarith only [entry_theta_power_013, entry_theta_power_014, entry_theta_power_002]

private theorem entry_theta_power_015 : (737 / 1250 : ℝ) ^ (13 / 4 : ℝ) ≤ (179602258353 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 737) (b := 1250) (c := 179602258353) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_016 : (57 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (40228449079 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 57) (b := 100) (c := 40228449079) (d := 250000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_017 : (325184282629 / 1000000000000 : ℝ) ≤ (8847 / 12500 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 8847) (b := 12500) (c := 325184282629) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_terminal_0_0 :
    (639 / 1000 : ℝ) * (737 / 1250 : ℝ) ^ (13 / 4 : ℝ) + 2 * (57 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * (8847 / 12500 : ℝ) ^ (13 / 4 : ℝ) := by
  nlinarith only [entry_theta_power_015, entry_theta_power_016, entry_theta_power_017]

private theorem entry_theta_power_018 : (163100388711 / 500000000000 : ℝ) ≤ (17711 / 25000 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 17711) (b := 25000) (c := 163100388711) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_terminal_1_0 :
    (639 / 1000 : ℝ) * (737 / 1250 : ℝ) ^ (13 / 4 : ℝ) + 2 * (57 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * (17711 / 25000 : ℝ) ^ (13 / 4 : ℝ) := by
  nlinarith only [entry_theta_power_015, entry_theta_power_016, entry_theta_power_018]

private theorem entry_theta_power_019 : (629 / 1250 : ℝ) ^ (13 / 4 : ℝ) ≤ (53657083081 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 629) (b := 1250) (c := 53657083081) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_020 : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (149702671043 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 149702671043) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

private theorem entry_theta_power_021 : (548159737229 / 1000000000000 : ℝ) ≤ (10389 / 12500 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 10389) (b := 12500) (c := 548159737229) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_terminal_0_1 :
    (639 / 1000 : ℝ) * (629 / 1250 : ℝ) ^ (13 / 4 : ℝ) + 2 * (69 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * (10389 / 12500 : ℝ) ^ (13 / 4 : ℝ) := by
  nlinarith only [entry_theta_power_019, entry_theta_power_020, entry_theta_power_021]

private theorem entry_theta_power_022 : (415849973 / 781250000 : ℝ) ≤ (20591 / 25000 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 20591) (b := 25000) (c := 415849973) (d := 781250000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h ⊢ <;> exact h

theorem original_entry_theta_terminal_1_1 :
    (639 / 1000 : ℝ) * (629 / 1250 : ℝ) ^ (13 / 4 : ℝ) + 2 * (69 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * (20591 / 25000 : ℝ) ^ (13 / 4 : ℝ) := by
  nlinarith only [entry_theta_power_019, entry_theta_power_020, entry_theta_power_022]

end HlawkaSchatten.AboveExponent.UpperRay
