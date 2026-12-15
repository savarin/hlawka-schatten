module

public import HlawkaSchatten.AboveExponent.UpperRay.PairFixedBudgetRules

/-! Original Q7 authored global and six short-pair fixed comparisons, own exact fences. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

private theorem fixed_power_000 : (69 / 100 : ℝ) ^ (9 / 4 : ℝ) ≤ (433920785631 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 433920785631) (d := 1000000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_001 : (442828399897 / 500000000000 : ℝ) ≤ (116 / 125 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 116) (b := 125) (c := 442828399897) (d := 500000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_002 : (207 / 1856 : ℝ) ^ (13 / 4 : ℝ) ≤ (801724609 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 207) (b := 1856) (c := 801724609) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_global_pair_budgets :
    pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) + pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ) < (196 / 1000 : ℝ) * (98 / 100 : ℝ) ∧
    (116 / 125 : ℝ) * pairFirstBase (69 / 100 : ℝ) (116 / 125 : ℝ) + pairSecondBase (69 / 100 : ℝ) (116 / 125 : ℝ) < (625 / 1000 : ℝ) * (286 / 1000 : ℝ) := by
  have h := pair_base_component_fences (R := (69 / 100 : ℝ)) (b := (116 / 125 : ℝ)) (RU := (433920785631 / 1000000000000 : ℝ)) (BL := (442828399897 / 500000000000 : ℝ)) (GU := (801724609 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_000 (by norm_num) fixed_power_001 (by convert! fixed_power_002 using 1 <;> norm_num)
  norm_num at h
  constructor
  · nlinarith only [h.1, h.2]
  · have hw := mul_le_mul_of_nonneg_left h.1 (by norm_num : (0 : ℝ) ≤ 116 / 125)
    nlinarith only [hw, h.2]

private theorem fixed_power_003 : (11 / 25 : ℝ) ^ (17 / 4 : ℝ) ≤ (7631569853 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 11) (b := 25) (c := 7631569853) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_004 : (11 / 25 : ℝ) ^ (13 / 4 : ℝ) ≤ (34688953877 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 11) (b := 25) (c := 34688953877) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_005 : (1 / 2 : ℝ) ^ (17 / 4 : ℝ) ≤ (26278012977 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 26278012977) (d := 500000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_006 : (979798011761 / 1000000000000 : ℝ) ≤ (458458847317 / 500000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 458458847317) (b := 500000000000) (c := 979798011761) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_007 : (1 / 2 : ℝ) ^ (9 / 4 : ℝ) ≤ (105112051907 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 2) (c := 105112051907) (d := 500000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_008 : (48368977237 / 50000000000 : ℝ) ≤ (979798011761 / 1000000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 979798011761) (b := 1000000000000) (c := 48368977237) (d := 50000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_009 : (75000000000 / 979798011761 : ℝ) ^ (13 / 4 : ℝ) ≤ (47182973 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 75000000000) (b := 979798011761) (c := 47182973) (d := 200000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_1 : (979798011761 / 1000000000000 : ℝ) ≤ shortPairHeadFloor (1 / 2 : ℝ) := by
  have hroot : (979798011761 / 1000000000000 : ℝ) ≤ (1 - (26278012977 / 500000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_006 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_005 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_1 :
    (116 / 125 : ℝ) < shortPairHeadFloor (1 / 2 : ℝ) ∧
      pairFirstBase (1 / 2 : ℝ) (shortPairHeadFloor (1 / 2 : ℝ)) + pairSecondBase (1 / 2 : ℝ) (shortPairHeadFloor (1 / 2 : ℝ)) < (196 / 1000 : ℝ) * (57 / 100 : ℝ) := by
  have h := pair_base_component_fences (R := (1 / 2 : ℝ)) (b := (979798011761 / 1000000000000 : ℝ)) (RU := (105112051907 / 500000000000 : ℝ)) (BL := (48368977237 / 50000000000 : ℝ)) (GU := (47182973 / 200000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_007 (by norm_num) fixed_power_008 (by convert! fixed_power_009 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (1 / 2 : ℝ)) (b0 := (979798011761 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_1
  have hk : pairFirstBase (1 / 2 : ℝ) (979798011761 / 1000000000000 : ℝ) + pairSecondBase (1 / 2 : ℝ) (979798011761 / 1000000000000 : ℝ) < (196 / 1000 : ℝ) * (57 / 100 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_1
    have hn : (116 / 125 : ℝ) < (979798011761 / 1000000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_010 : (383 / 500 : ℝ) ^ (17 / 4 : ℝ) ≤ (322086313737 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 383) (b := 500) (c := 322086313737) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_011 : (159 / 500 : ℝ) ^ (17 / 4 : ℝ) ≤ (1919796823 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 159) (b := 500) (c := 1919796823) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_1 : (383 / 500 : ℝ) ^ (17 / 4 : ℝ) + (159 / 500 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_010, fixed_power_011]

theorem original_short_secant_1 : 0 < (1 / 2 : ℝ) * (57 / 100 : ℝ) + ((7 / 5 : ℝ) - (57 / 100 : ℝ)) / (87 / 100 : ℝ) * (383 / 500 : ℝ) - 1 := by norm_num

theorem original_short_first_diagonal_1 : (57 / 100 : ℝ) / (((7 / 5 : ℝ) - (57 / 100 : ℝ)) / (87 / 100 : ℝ) + 100 / 119) ≤ (159 / 500 : ℝ) := by norm_num

private theorem fixed_power_012 : (3 / 5 : ℝ) ^ (17 / 4 : ℝ) ≤ (114062481089 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 5) (c := 114062481089) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_013 : (240980096477 / 250000000000 : ℝ) ≤ (855411239499 / 1000000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 855411239499) (b := 1000000000000) (c := 240980096477) (d := 250000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_014 : (3 / 5 : ℝ) ^ (9 / 4 : ℝ) ≤ (158420112623 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 5) (c := 158420112623) (d := 500000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_015 : (188406937017 / 200000000000 : ℝ) ≤ (240980096477 / 250000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 240980096477) (b := 250000000000) (c := 188406937017) (d := 200000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_016 : (22500000000 / 240980096477 : ℝ) ^ (13 / 4 : ℝ) ≤ (449939757 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 22500000000) (b := 240980096477) (c := 449939757) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_2 : (240980096477 / 250000000000 : ℝ) ≤ shortPairHeadFloor (3 / 5 : ℝ) := by
  have hroot : (240980096477 / 250000000000 : ℝ) ≤ (1 - (114062481089 / 1000000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_013 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_012 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_2 :
    (116 / 125 : ℝ) < shortPairHeadFloor (3 / 5 : ℝ) ∧
      pairFirstBase (3 / 5 : ℝ) (shortPairHeadFloor (3 / 5 : ℝ)) + pairSecondBase (3 / 5 : ℝ) (shortPairHeadFloor (3 / 5 : ℝ)) < (196 / 1000 : ℝ) * (37 / 50 : ℝ) := by
  have h := pair_base_component_fences (R := (3 / 5 : ℝ)) (b := (240980096477 / 250000000000 : ℝ)) (RU := (158420112623 / 500000000000 : ℝ)) (BL := (188406937017 / 200000000000 : ℝ)) (GU := (449939757 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_014 (by norm_num) fixed_power_015 (by convert! fixed_power_016 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (3 / 5 : ℝ)) (b0 := (240980096477 / 250000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_2
  have hk : pairFirstBase (3 / 5 : ℝ) (240980096477 / 250000000000 : ℝ) + pairSecondBase (3 / 5 : ℝ) (240980096477 / 250000000000 : ℝ) < (196 / 1000 : ℝ) * (37 / 50 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_2
    have hn : (116 / 125 : ℝ) < (240980096477 / 250000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_017 : (749 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (146392129919 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 749) (b := 1000) (c := 146392129919) (d := 500000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_018 : (463 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (9476745561 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 463) (b := 1000) (c := 9476745561) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_2 : (749 / 1000 : ℝ) ^ (17 / 4 : ℝ) + (463 / 1000 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_017, fixed_power_018]

theorem original_short_secant_2 : 0 < (3 / 5 : ℝ) * (37 / 50 : ℝ) + ((7 / 5 : ℝ) - (37 / 50 : ℝ)) / (87 / 100 : ℝ) * (749 / 1000 : ℝ) - 1 := by norm_num

theorem original_short_first_diagonal_2 : (37 / 50 : ℝ) / (((7 / 5 : ℝ) - (37 / 50 : ℝ)) / (87 / 100 : ℝ) + 100 / 119) ≤ (463 / 1000 : ℝ) := by norm_num

private theorem fixed_power_019 : (151 / 250 : ℝ) ^ (17 / 4 : ℝ) ≤ (2346588753 / 20000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 151) (b := 250) (c := 2346588753) (d := 20000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_020 : (963052913253 / 1000000000000 : ℝ) ≤ (426072141469 / 500000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 426072141469) (b := 500000000000) (c := 963052913253) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_021 : (151 / 250 : ℝ) ^ (9 / 4 : ℝ) ≤ (321612642127 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 151) (b := 250) (c := 321612642127) (d := 1000000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_022 : (470328717641 / 500000000000 : ℝ) ≤ (963052913253 / 1000000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 963052913253) (b := 1000000000000) (c := 470328717641) (d := 500000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_023 : (30200000000 / 321017637751 : ℝ) ^ (13 / 4 : ℝ) ≤ (230554531 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 30200000000) (b := 321017637751) (c := 230554531) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_3 : (963052913253 / 1000000000000 : ℝ) ≤ shortPairHeadFloor (151 / 250 : ℝ) := by
  have hroot : (963052913253 / 1000000000000 : ℝ) ≤ (1 - (2346588753 / 20000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_020 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_019 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_3 :
    (116 / 125 : ℝ) < shortPairHeadFloor (151 / 250 : ℝ) ∧
      pairFirstBase (151 / 250 : ℝ) (shortPairHeadFloor (151 / 250 : ℝ)) + pairSecondBase (151 / 250 : ℝ) (shortPairHeadFloor (151 / 250 : ℝ)) < (196 / 1000 : ℝ) * (37 / 50 : ℝ) := by
  have h := pair_base_component_fences (R := (151 / 250 : ℝ)) (b := (963052913253 / 1000000000000 : ℝ)) (RU := (321612642127 / 1000000000000 : ℝ)) (BL := (470328717641 / 500000000000 : ℝ)) (GU := (230554531 / 500000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_021 (by norm_num) fixed_power_022 (by convert! fixed_power_023 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (151 / 250 : ℝ)) (b0 := (963052913253 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_3
  have hk : pairFirstBase (151 / 250 : ℝ) (963052913253 / 1000000000000 : ℝ) + pairSecondBase (151 / 250 : ℝ) (963052913253 / 1000000000000 : ℝ) < (196 / 1000 : ℝ) * (37 / 50 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_3
    have hn : (116 / 125 : ℝ) < (963052913253 / 1000000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_024 : (147 / 200 : ℝ) ^ (17 / 4 : ℝ) ≤ (270222303077 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 147) (b := 200) (c := 270222303077) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_025 : (517 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (12116154533 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 517) (b := 1000) (c := 12116154533) (d := 200000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_3 : (147 / 200 : ℝ) ^ (17 / 4 : ℝ) + (517 / 1000 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_024, fixed_power_025]

theorem original_short_secant_3 : 0 < (151 / 250 : ℝ) * (37 / 50 : ℝ) + ((7 / 5 : ℝ) - (37 / 50 : ℝ)) / (87 / 100 : ℝ) * (147 / 200 : ℝ) - 1 := by norm_num

private theorem fixed_power_026 : (5043 / 14500 : ℝ) ^ (13 / 4 : ℝ) ≤ (32306740201 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 5043) (b := 14500) (c := 32306740201) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_027 : (117177509989 / 1000000000000 : ℝ) ≤ (517 / 1000 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 517) (b := 1000) (c := 117177509989) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_second_diagonal_3 :
    (639 / 1000 : ℝ) * (max 0 ((37 / 50 : ℝ) - (((7 / 5 : ℝ) - (37 / 50 : ℝ)) / (87 / 100 : ℝ)) * (517 / 1000 : ℝ))) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * (517 / 1000 : ℝ) ^ (13 / 4 : ℝ) := by
  norm_num
  nlinarith only [fixed_power_026, fixed_power_004, fixed_power_027]

private theorem fixed_power_028 : (161 / 250 : ℝ) ^ (17 / 4 : ℝ) ≤ (77043311343 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 161) (b := 250) (c := 77043311343) (d := 500000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_029 : (953113084843 / 1000000000000 : ℝ) ≤ (407693548951 / 500000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 407693548951) (b := 500000000000) (c := 953113084843) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_030 : (161 / 250 : ℝ) ^ (9 / 4 : ℝ) ≤ (74305882627 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 161) (b := 250) (c := 74305882627) (d := 200000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_031 : (924931779879 / 1000000000000 : ℝ) ≤ (953113084843 / 1000000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 953113084843) (b := 1000000000000) (c := 924931779879) (d := 1000000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_032 : (4200000000 / 41439699341 : ℝ) ^ (13 / 4 : ℝ) ≤ (73428773 / 125000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 4200000000) (b := 41439699341) (c := 73428773) (d := 125000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_4 : (953113084843 / 1000000000000 : ℝ) ≤ shortPairHeadFloor (161 / 250 : ℝ) := by
  have hroot : (953113084843 / 1000000000000 : ℝ) ≤ (1 - (77043311343 / 500000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_029 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_028 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_4 :
    (116 / 125 : ℝ) < shortPairHeadFloor (161 / 250 : ℝ) ∧
      pairFirstBase (161 / 250 : ℝ) (shortPairHeadFloor (161 / 250 : ℝ)) + pairSecondBase (161 / 250 : ℝ) (shortPairHeadFloor (161 / 250 : ℝ)) < (196 / 1000 : ℝ) * (21 / 25 : ℝ) := by
  have h := pair_base_component_fences (R := (161 / 250 : ℝ)) (b := (953113084843 / 1000000000000 : ℝ)) (RU := (74305882627 / 200000000000 : ℝ)) (BL := (924931779879 / 1000000000000 : ℝ)) (GU := (73428773 / 125000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_030 (by norm_num) fixed_power_031 (by convert! fixed_power_032 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (161 / 250 : ℝ)) (b0 := (953113084843 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_4
  have hk : pairFirstBase (161 / 250 : ℝ) (953113084843 / 1000000000000 : ℝ) + pairSecondBase (161 / 250 : ℝ) (953113084843 / 1000000000000 : ℝ) < (196 / 1000 : ℝ) * (21 / 25 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_4
    have hn : (116 / 125 : ℝ) < (953113084843 / 1000000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_033 : (721 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (124507318363 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 721) (b := 1000) (c := 124507318363) (d := 500000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_034 : (277 / 500 : ℝ) ^ (17 / 4 : ℝ) ≤ (40633712591 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 277) (b := 500) (c := 40633712591) (d := 500000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_4 : (721 / 1000 : ℝ) ^ (17 / 4 : ℝ) + (277 / 500 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_033, fixed_power_034]

theorem original_short_secant_4 : 0 < (161 / 250 : ℝ) * (21 / 25 : ℝ) + ((7 / 5 : ℝ) - (21 / 25 : ℝ)) / (87 / 100 : ℝ) * (721 / 1000 : ℝ) - 1 := by norm_num

private theorem fixed_power_035 : (5257 / 10875 : ℝ) ^ (13 / 4 : ℝ) ≤ (94189677961 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 5257) (b := 10875) (c := 94189677961) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_036 : (29338420643 / 200000000000 : ℝ) ≤ (277 / 500 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 277) (b := 500) (c := 29338420643) (d := 200000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_second_diagonal_4 :
    (639 / 1000 : ℝ) * (max 0 ((21 / 25 : ℝ) - (((7 / 5 : ℝ) - (21 / 25 : ℝ)) / (87 / 100 : ℝ)) * (277 / 500 : ℝ))) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * (277 / 500 : ℝ) ^ (13 / 4 : ℝ) := by
  norm_num
  nlinarith only [fixed_power_035, fixed_power_004, fixed_power_036]

private theorem fixed_power_037 : (667 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (178868882683 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 667) (b := 1000) (c := 178868882683) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_038 : (473108191183 / 500000000000 : ℝ) ≤ (158120967581 / 200000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 158120967581) (b := 200000000000) (c := 473108191183) (d := 500000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_039 : (667 / 1000 : ℝ) ^ (9 / 4 : ℝ) ≤ (402052832689 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 667) (b := 1000) (c := 402052832689) (d := 1000000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_040 : (914080622141 / 1000000000000 : ℝ) ≤ (473108191183 / 500000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 473108191183) (b := 500000000000) (c := 914080622141) (d := 1000000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_041 : (50025000000 / 473108191183 : ℝ) ^ (13 / 4 : ℝ) ≤ (674118969 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 50025000000) (b := 473108191183) (c := 674118969) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_5 : (473108191183 / 500000000000 : ℝ) ≤ shortPairHeadFloor (667 / 1000 : ℝ) := by
  have hroot : (473108191183 / 500000000000 : ℝ) ≤ (1 - (178868882683 / 1000000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_038 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_037 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_5 :
    (116 / 125 : ℝ) < shortPairHeadFloor (667 / 1000 : ℝ) ∧
      pairFirstBase (667 / 1000 : ℝ) (shortPairHeadFloor (667 / 1000 : ℝ)) + pairSecondBase (667 / 1000 : ℝ) (shortPairHeadFloor (667 / 1000 : ℝ)) < (196 / 1000 : ℝ) * (91 / 100 : ℝ) := by
  have h := pair_base_component_fences (R := (667 / 1000 : ℝ)) (b := (473108191183 / 500000000000 : ℝ)) (RU := (402052832689 / 1000000000000 : ℝ)) (BL := (914080622141 / 1000000000000 : ℝ)) (GU := (674118969 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_039 (by norm_num) fixed_power_040 (by convert! fixed_power_041 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (667 / 1000 : ℝ)) (b0 := (473108191183 / 500000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_5
  have hk : pairFirstBase (667 / 1000 : ℝ) (473108191183 / 500000000000 : ℝ) + pairSecondBase (667 / 1000 : ℝ) (473108191183 / 500000000000 : ℝ) < (196 / 1000 : ℝ) * (91 / 100 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_5
    have hn : (116 / 125 : ℝ) < (473108191183 / 500000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_042 : (703 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (223645483127 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 703) (b := 1000) (c := 223645483127) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_043 : (591 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (21393251137 / 200000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 591) (b := 1000) (c := 21393251137) (d := 200000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_5 : (703 / 1000 : ℝ) ^ (17 / 4 : ℝ) + (591 / 1000 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_042, fixed_power_043]

theorem original_short_secant_5 : 0 < (667 / 1000 : ℝ) * (91 / 100 : ℝ) + ((7 / 5 : ℝ) - (91 / 100 : ℝ)) / (87 / 100 : ℝ) * (703 / 1000 : ℝ) - 1 := by norm_num

private theorem fixed_power_044 : (16737 / 29000 : ℝ) ^ (13 / 4 : ℝ) ≤ (41888881863 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 16737) (b := 29000) (c := 41888881863) (d := 250000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_045 : (22623996549 / 125000000000 : ℝ) ≤ (591 / 1000 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 591) (b := 1000) (c := 22623996549) (d := 125000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_second_diagonal_5 :
    (639 / 1000 : ℝ) * (max 0 ((91 / 100 : ℝ) - (((7 / 5 : ℝ) - (91 / 100 : ℝ)) / (87 / 100 : ℝ)) * (591 / 1000 : ℝ))) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * (591 / 1000 : ℝ) ^ (13 / 4 : ℝ) := by
  norm_num
  nlinarith only [fixed_power_044, fixed_power_004, fixed_power_045]

private theorem fixed_power_046 : (693 / 1000 : ℝ) ^ (17 / 4 : ℝ) ≤ (52608540777 / 250000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 693) (b := 1000) (c := 52608540777) (d := 250000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_047 : (937188433353 / 1000000000000 : ℝ) ≤ (18975988937 / 25000000000 : ℝ) ^ (4 / 17 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 18975988937) (b := 25000000000) (c := 937188433353) (d := 1000000000000)
    (m := 4) (n := 17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_048 : (693 / 1000 : ℝ) ^ (9 / 4 : ℝ) ≤ (8763544041 / 20000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 693) (b := 1000) (c := 8763544041) (d := 20000000000)
    (m := 9) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_049 : (899950753523 / 1000000000000 : ℝ) ≤ (937188433353 / 1000000000000 : ℝ) ^ (13 / 8 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 937188433353) (b := 1000000000000) (c := 899950753523) (d := 1000000000000)
    (m := 13) (n := 8) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_050 : (34650000000 / 312396144451 : ℝ) ^ (13 / 4 : ℝ) ≤ (393742341 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 34650000000) (b := 312396144451) (c := 393742341) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem short_head_lower_6 : (937188433353 / 1000000000000 : ℝ) ≤ shortPairHeadFloor (693 / 1000 : ℝ) := by
  have hroot : (937188433353 / 1000000000000 : ℝ) ≤ (1 - (52608540777 / 250000000000 : ℝ) - (7631569853 / 250000000000 : ℝ)) ^ (4 / 17 : ℝ) := by
    convert! fixed_power_047 using 1 <;> norm_num
  exact short_pair_head_floor_lower fixed_power_046 fixed_power_003 (by norm_num) hroot

theorem original_short_pair_endpoint_6 :
    (116 / 125 : ℝ) < shortPairHeadFloor (693 / 1000 : ℝ) ∧
      pairFirstBase (693 / 1000 : ℝ) (shortPairHeadFloor (693 / 1000 : ℝ)) + pairSecondBase (693 / 1000 : ℝ) (shortPairHeadFloor (693 / 1000 : ℝ)) < (196 / 1000 : ℝ) * (49 / 50 : ℝ) := by
  have h := pair_base_component_fences (R := (693 / 1000 : ℝ)) (b := (937188433353 / 1000000000000 : ℝ)) (RU := (8763544041 / 20000000000 : ℝ)) (BL := (899950753523 / 1000000000000 : ℝ)) (GU := (393742341 / 500000000000 : ℝ)) (by norm_num) (by norm_num) fixed_power_048 (by norm_num) fixed_power_049 (by convert! fixed_power_050 using 1 <;> norm_num)
  norm_num at h
  have ha := pair_base_antitone (R := (693 / 1000 : ℝ)) (b0 := (937188433353 / 1000000000000 : ℝ)) (by norm_num) (by norm_num) short_head_lower_6
  have hk : pairFirstBase (693 / 1000 : ℝ) (937188433353 / 1000000000000 : ℝ) + pairSecondBase (693 / 1000 : ℝ) (937188433353 / 1000000000000 : ℝ) < (196 / 1000 : ℝ) * (49 / 50 : ℝ) := by nlinarith only [h.1, h.2]
  constructor
  · have hl := short_head_lower_6
    have hn : (116 / 125 : ℝ) < (937188433353 / 1000000000000 : ℝ) := by norm_num
    linarith only [hl, hn]
  · nlinarith only [hk, ha.1, ha.2]

private theorem fixed_power_051 : (67 / 100 : ℝ) ^ (17 / 4 : ℝ) ≤ (182313114999 / 1000000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 67) (b := 100) (c := 182313114999) (d := 1000000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_052 : (319 / 500 : ℝ) ^ (17 / 4 : ℝ) ≤ (14807709459 / 100000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 319) (b := 500) (c := 14807709459) (d := 100000000000)
    (m := 17) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_unit_reserve_6 : (67 / 100 : ℝ) ^ (17 / 4 : ℝ) + (319 / 500 : ℝ) ^ (17 / 4 : ℝ) < (331 / 1000 : ℝ) := by
  nlinarith only [fixed_power_051, fixed_power_052]

theorem original_short_secant_6 : 0 < (693 / 1000 : ℝ) * (49 / 50 : ℝ) + ((7 / 5 : ℝ) - (49 / 50 : ℝ)) / (87 / 100 : ℝ) * (67 / 100 : ℝ) - 1 := by norm_num

private theorem fixed_power_053 : (84 / 125 : ℝ) ^ (13 / 4 : ℝ) ≤ (137378933887 / 500000000000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 84) (b := 125) (c := 137378933887) (d := 500000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

private theorem fixed_power_054 : (232095759543 / 1000000000000 : ℝ) ≤ (319 / 500 : ℝ) ^ (13 / 4 : ℝ) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 319) (b := 500) (c := 232095759543) (d := 1000000000000)
    (m := 13) (n := 4) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem original_short_second_diagonal_6 :
    (639 / 1000 : ℝ) * (max 0 ((49 / 50 : ℝ) - (((7 / 5 : ℝ) - (49 / 50 : ℝ)) / (87 / 100 : ℝ)) * (319 / 500 : ℝ))) ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * (319 / 500 : ℝ) ^ (13 / 4 : ℝ) := by
  norm_num
  nlinarith only [fixed_power_053, fixed_power_004, fixed_power_054]

theorem original_short_transport_anchors : (4 / 5 : ℝ) ^ (4 : ℕ) < (517 / 1000 : ℝ) ∧
    (98 / 100 : ℝ) - ((42 / 100 : ℝ) / (87 / 100 : ℝ)) * (517 / 1000 : ℝ) < (4 / 5 : ℝ) := by norm_num

end HlawkaSchatten.AboveExponent.UpperRay
