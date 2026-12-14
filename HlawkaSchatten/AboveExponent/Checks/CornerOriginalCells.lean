/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# The six original fixed corner comparisons

These are the literal constants of the written corner table. Every
rational-power comparison is reduced to integer powers by the kernel.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Checks.RationalPower

/-- Original fixed scalar corner cell0, including both closed exponent endpoints. -/
theorem corner_original_cell_0 :
    (2 : ℝ) ^ (1 - 1 / (43 / 25 : ℝ)) ≤ (13367 / 10000 : ℝ) ∧
      ((43 / 25 : ℝ) * (13367 / 10000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((43 / 25 : ℝ) + 1) / ((43 / 25 : ℝ) - 1)) ≤ (157 / 5000 : ℝ) ∧
      (129 / 5000 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (43 / 25 : ℝ) ∧
      (157 / 5000 : ℝ) / (1 - 2 * (157 / 5000 : ℝ)) < (1 + 1 / (43 / 25 : ℝ)) * (2 * (0 / 1 : ℝ) + (129 / 5000 : ℝ)) := by
  have hC : (2 : ℝ) ^ (18 / 43 : ℝ) ≤ (13367 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 13367) (d := 10000) (m := 18) (n := 43) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (574781 / 1437500 : ℝ) ^ (34 / 9 : ℝ) ≤ (157 / 5000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 574781) (b := 1437500) (c := 157) (d := 5000) (m := 34) (n := 9) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (129 / 10000 : ℝ) ≤ (2 / 25 : ℝ) ^ (43 / 25 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 129) (d := 10000) (m := 43) (n := 25) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

/-- Original fixed scalar corner cell1, including both closed exponent endpoints. -/
theorem corner_original_cell_1 :
    (2 : ℝ) ^ (1 - 1 / (87 / 50 : ℝ)) ≤ (13429 / 10000 : ℝ) ∧
      ((87 / 50 : ℝ) * (13429 / 10000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((87 / 50 : ℝ) + 1) / ((87 / 50 : ℝ) - 1)) ≤ (357 / 10000 : ℝ) ∧
      (123 / 5000 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (87 / 50 : ℝ) ∧
      (357 / 10000 : ℝ) / (1 - 2 * (357 / 10000 : ℝ)) < (1 + 1 / (87 / 50 : ℝ)) * (2 * (57 / 20000 : ℝ) + (123 / 5000 : ℝ)) := by
  have hC : (2 : ℝ) ^ (37 / 87 : ℝ) ≤ (13429 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 13429) (d := 10000) (m := 37) (n := 87) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (1168323 / 2875000 : ℝ) ^ (137 / 37 : ℝ) ≤ (357 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 1168323) (b := 2875000) (c := 357) (d := 10000) (m := 137) (n := 37) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (123 / 10000 : ℝ) ≤ (2 / 25 : ℝ) ^ (87 / 50 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 123) (d := 10000) (m := 87) (n := 50) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

/-- Original fixed scalar corner cell2, including both closed exponent endpoints. -/
theorem corner_original_cell_2 :
    (2 : ℝ) ^ (1 - 1 / (89 / 50 : ℝ)) ≤ (271 / 200 : ℝ) ∧
      ((89 / 50 : ℝ) * (271 / 200 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((89 / 50 : ℝ) + 1) / ((89 / 50 : ℝ) - 1)) ≤ (453 / 10000 : ℝ) ∧
      (111 / 5000 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (89 / 50 : ℝ) ∧
      (453 / 10000 : ℝ) / (1 - 2 * (453 / 10000 : ℝ)) < (1 + 1 / (89 / 50 : ℝ)) * (2 * (171 / 20000 : ℝ) + (111 / 5000 : ℝ)) := by
  have hC : (2 : ℝ) ^ (39 / 89 : ℝ) ≤ (271 / 200 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 271) (d := 200) (m := 39) (n := 89) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (24119 / 57500 : ℝ) ^ (139 / 39 : ℝ) ≤ (453 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 24119) (b := 57500) (c := 453) (d := 10000) (m := 139) (n := 39) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (111 / 10000 : ℝ) ≤ (2 / 25 : ℝ) ^ (89 / 50 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 111) (d := 10000) (m := 89) (n := 50) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

/-- Original fixed scalar corner cell3, including both closed exponent endpoints. -/
theorem corner_original_cell_3 :
    (2 : ℝ) ^ (1 - 1 / (183 / 100 : ℝ)) ≤ (2739 / 2000 : ℝ) ∧
      ((183 / 100 : ℝ) * (2739 / 2000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((183 / 100 : ℝ) + 1) / ((183 / 100 : ℝ) - 1)) ≤ (59 / 1000 : ℝ) ∧
      (49 / 2500 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (183 / 100 : ℝ) ∧
      (59 / 1000 : ℝ) / (1 - 2 * (59 / 1000 : ℝ)) < (1 + 1 / (183 / 100 : ℝ)) * (2 * (399 / 20000 : ℝ) + (49 / 2500 : ℝ)) := by
  have hC : (2 : ℝ) ^ (83 / 183 : ℝ) ≤ (2739 / 2000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 2739) (d := 2000) (m := 83) (n := 183) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (501237 / 1150000 : ℝ) ^ (283 / 83 : ℝ) ≤ (59 / 1000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 501237) (b := 1150000) (c := 59) (d := 1000) (m := 283) (n := 83) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (49 / 5000 : ℝ) ≤ (2 / 25 : ℝ) ^ (183 / 100 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 49) (d := 5000) (m := 183) (n := 100) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

/-- Original fixed scalar corner cell4, including both closed exponent endpoints. -/
theorem corner_original_cell_4 :
    (2 : ℝ) ^ (1 - 1 / (19 / 10 : ℝ)) ≤ (13887 / 10000 : ℝ) ∧
      ((19 / 10 : ℝ) * (13887 / 10000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((19 / 10 : ℝ) + 1) / ((19 / 10 : ℝ) - 1)) ≤ (813 / 10000 : ℝ) ∧
      (41 / 2500 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (19 / 10 : ℝ) ∧
      (813 / 10000 : ℝ) / (1 - 2 * (813 / 10000 : ℝ)) < (1 + 1 / (19 / 10 : ℝ)) * (2 * (171 / 5000 : ℝ) + (41 / 2500 : ℝ)) := by
  have hC : (2 : ℝ) ^ (9 / 19 : ℝ) ≤ (13887 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 13887) (d := 10000) (m := 9) (n := 19) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (263853 / 575000 : ℝ) ^ (29 / 9 : ℝ) ≤ (813 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 263853) (b := 575000) (c := 813) (d := 10000) (m := 29) (n := 9) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (41 / 5000 : ℝ) ≤ (2 / 25 : ℝ) ^ (19 / 10 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 41) (d := 5000) (m := 19) (n := 10) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

/-- Original fixed scalar corner cell5, including both closed exponent endpoints. -/
theorem corner_original_cell_5 :
    (2 : ℝ) ^ (1 - 1 / (2 / 1 : ℝ)) ≤ (14143 / 10000 : ℝ) ∧
      ((2 / 1 : ℝ) * (14143 / 10000 : ℝ) * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^
        (((2 / 1 : ℝ) + 1) / ((2 / 1 : ℝ) - 1)) ≤ (1191 / 10000 : ℝ) ∧
      (8 / 625 : ℝ) ≤ 2 * (2 / 25 : ℝ) ^ (2 / 1 : ℝ) ∧
      (1191 / 10000 : ℝ) / (1 - 2 * (1191 / 10000 : ℝ)) < (1 + 1 / (2 / 1 : ℝ)) * (2 * (1083 / 20000 : ℝ) + (8 / 625 : ℝ)) := by
  have hC : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (14143 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 2) (b := 1) (c := 14143) (d := 10000) (m := 1) (n := 2) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hZ : (14143 / 28750 : ℝ) ^ (3 / 1 : ℝ) ≤ (1191 / 10000 : ℝ) :=
    by
    convert! (natRat_rpow_le_iff (a := 14143) (b := 28750) (c := 1191) (d := 10000) (m := 3) (n := 1) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  have hR : (4 / 625 : ℝ) ≤ (2 / 25 : ℝ) ^ (2 / 1 : ℝ) :=
    by
    convert! (le_natRat_rpow_iff (a := 2) (b := 25) (c := 4) (d := 625) (m := 2) (n := 1) (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hC using 1 <;> norm_num
  · convert! hZ using 1 <;> norm_num
  · nlinarith only [hR]
  · norm_num

end HlawkaSchatten.AboveExponent
