module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell2
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 2500 : ℝ)], ![(16 / 25 : ℝ), (19 / 50 : ℝ), (23 / 50 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (133 / 1250 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (23 / 50 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (209 / 2500 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (23 / 50 : ℝ)], ![(21 / 25 : ℝ), (16 / 25 : ℝ), (114 / 625 : ℝ)], ![(21 / 25 : ℝ), (16 / 25 : ℝ), (23 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq2 : 0 ≤ (-2185 / 2262 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 1131 : ℝ) * m + (11666 / 5655 : ℝ))
    (hq3 : 0 ≤ (-9125 / 2262 : ℝ) * a + (-2500 / 1131 : ℝ) * m + (4070 / 1131 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-12595 / 4524 : ℝ) * a + (-2500 / 1131 : ℝ) * m + (15826 / 5655 : ℝ), (1285 / 4524 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7142 / 5655 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-15 / 4 : ℝ) * a + (50 / 13 : ℝ) * b + (61 / 65 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-11025 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (1935 / 442 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    (hq3 : 0 ≤ (2185 / 1768 : ℝ) * a + (2175 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5833 / 2210 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-15 / 4 : ℝ) * a + (-50 / 13 : ℝ) * b + (316 / 65 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (4395 / 1768 : ℝ) * a + (2175 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7601 / 2210 : ℝ), (-8815 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (7907 / 2210 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq2 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ))
    (hq3 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (13545 / 3764 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-33889 / 18820 : ℝ), (-4135 / 3764 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (529011 / 244660 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (15 / 4 : ℝ) * a + (50 / 13 : ℝ) * b + (-1199 / 260 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ))
    (hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    (hq3 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (15 / 4 : ℝ) * a + (-50 / 13 : ℝ) * b + (-179 / 260 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-505 / 347 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-10332 / 22555 : ℝ), (2745 / 694 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-10769 / 3470 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ))
    (hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-62975 / 29406 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (35887 / 19604 : ℝ), (-5 : ℝ) * a + (6425 / 29406 : ℝ) * b + (2500 / 1131 : ℝ) * m + (303879 / 98020 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (5 : ℝ) * a + (-75 / 26 : ℝ) * b + (-547 / 260 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ))
    (hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    (hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-75 / 26 : ℝ) * b + (1377 / 260 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (5655 / 941 : ℝ) * a + (45375 / 24466 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-1108477 / 244660 : ℝ), (-950 / 941 : ℝ) * a + (-92425 / 24466 : ℝ) * b + (2500 / 941 : ℝ) * m + (100871 / 48932 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ))
    (hq3 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (34575 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-3589 / 5746 : ℝ), (-5 : ℝ) * a + (-12475 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (103251 / 28730 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (5 : ℝ) * a + (75 / 26 : ℝ) * b + (-328 / 65 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ))
    (hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (33275 / 9022 : ℝ) * b + (1250 / 347 : ℝ) * m + (-8425 / 4511 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (1425 / 9022 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-85571 / 22555 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-5 : ℝ) * a + (75 / 26 : ℝ) * b + (153 / 65 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (2210 / 347 : ℝ) * a + (-3625 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-71691 / 22555 : ℝ), (-475 / 347 : ℝ) * a + (12300 / 4511 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5649 / 4511 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-50 / 13 : ℝ) * b + (150 / 73 : ℝ) * m + (1439 / 949 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 73 : ℝ) * m + (9744 / 4745 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (5 : ℝ) * a + (150 / 73 : ℝ) * m + (-1513 / 365 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (-2583 / 949 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 73 : ℝ) * m + (1073 / 365 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-5 : ℝ) * a + (150 / 73 : ℝ) * m + (1188 / 365 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-50 / 73 : ℝ) * m + (-6754 / 4745 : ℝ), (-50 / 73 : ℝ) * m + (23 / 73 : ℝ), (50 / 13 : ℝ) * b + (150 / 73 : ℝ) * m + (-2284 / 949 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ))
    (hq1 : 0 ≤ (-289 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (1153 / 365 : ℝ))
    (hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq3 : 0 ≤ (76 / 73 : ℝ) * a + (-2662 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (1348 / 949 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (-308 / 73 : ℝ) * a + (57 / 73 : ℝ) * b + (-150 / 73 : ℝ) * m + (1248 / 365 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (57 / 73 : ℝ) * a + (-2909 / 949 : ℝ) * b + (-150 / 73 : ℝ) * m + (1595 / 949 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (346 / 73 : ℝ) * a + (3403 / 949 : ℝ) * b + (50 / 73 : ℝ) * m + (-25629 / 4745 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ))
    (hq1 : 0 ≤ (76 / 73 : ℝ) * a + (4638 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (-2375 / 949 : ℝ))
    (hq2 : 0 ≤ (441 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (-1548 / 365 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-384 / 73 : ℝ) * a + (-3897 / 949 : ℝ) * b + (50 / 73 : ℝ) * m + (28099 / 4745 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (57 / 73 : ℝ) * a + (4391 / 949 : ℝ) * b + (-150 / 73 : ℝ) * m + (-2128 / 949 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (422 / 73 : ℝ) * a + (57 / 73 : ℝ) * b + (-150 / 73 : ℝ) * m + (-1453 / 365 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ), (-19 / 73 : ℝ) * a + (-19 / 73 : ℝ) * b + (50 / 73 : ℝ) * m + (19 / 73 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-2185 / 2262 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 1131 : ℝ) * m + (11666 / 5655 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-9125 / 2262 : ℝ) * a + (-2500 / 1131 : ℝ) * m + (4070 / 1131 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
        have hq2 : 0 ≤ (-2185 / 2262 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 1131 : ℝ) * m + (11666 / 5655 : ℝ) := by linarith
        have hq3 : 0 ≤ (-9125 / 2262 : ℝ) * a + (-2500 / 1131 : ℝ) * m + (4070 / 1131 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-11025 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (1935 / 442 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-11025 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (1935 / 442 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (2185 / 1768 : ℝ) * a + (2175 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5833 / 2210 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ)
          ·
            have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs18 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ) := by linarith
                      have hq3 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs21 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ) := by linarith
                have hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs23 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs25 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ) := by linarith
                    have hq3 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs28 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
        ·
          by_cases hs29 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ)
          ·
            have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (33275 / 9022 : ℝ) * b + (1250 / 347 : ℝ) * m + (-8425 / 4511 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (1425 / 9022 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-85571 / 22555 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ)
                    ·
                      by_cases hs39 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ) := by linarith
                        have hq3 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 73 : ℝ) * m + (-1628 / 365 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (1140 / 949 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (33275 / 9022 : ℝ) * b + (1250 / 347 : ℝ) * m + (-8425 / 4511 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (1425 / 9022 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-85571 / 22555 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ) := by linarith
                have hq1 : 0 ≤ (-289 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (1153 / 365 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (76 / 73 : ℝ) * a + (-2662 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (1348 / 949 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-1425 / 11492 : ℝ) * b + (625 / 221 : ℝ) * m + (85571 / 28730 : ℝ) := by linarith
                    have hq3 : 0 ≤ (45625 / 11492 : ℝ) * b + (-625 / 221 : ℝ) * m + (-7125 / 5746 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-475 / 347 : ℝ) * a + (33275 / 9022 : ℝ) * b + (1250 / 347 : ℝ) * m + (-8425 / 4511 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 347 : ℝ) * a + (33275 / 9022 : ℝ) * b + (1250 / 347 : ℝ) * m + (-8425 / 4511 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (2210 / 347 : ℝ) * a + (1425 / 9022 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-85571 / 22555 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-289 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (1153 / 365 : ℝ) := by linarith
                      have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (76 / 73 : ℝ) * a + (-2662 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (1348 / 949 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ) := by linarith
          have hq1 : 0 ≤ (76 / 73 : ℝ) * a + (4638 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (-2375 / 949 : ℝ) := by linarith
          have hq2 : 0 ≤ (441 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (-1548 / 365 : ℝ) := by linarith
          have hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs53 : 0 ≤ (-11025 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (1935 / 442 : ℝ)
    ·
      by_cases hs54 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (2185 / 1768 : ℝ) * a + (2175 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5833 / 2210 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-11025 / 1768 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (1935 / 442 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (2185 / 1768 : ℝ) * a + (2175 / 442 : ℝ) * b + (-625 / 221 : ℝ) * m + (-5833 / 2210 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ)
            ·
              have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
              have hq2 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ) := by linarith
              have hq3 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (-2583 / 949 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 73 : ℝ) * m + (1073 / 365 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (-2583 / 949 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 73 : ℝ) * m + (1073 / 365 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ) := by linarith
                have hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
          have hq2 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ) := by linarith
          have hq3 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
          have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (-2583 / 949 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 73 : ℝ) * m + (1073 / 365 : ℝ) := by linarith
          have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (285 / 1882 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 941 : ℝ) * m + (136059 / 122330 : ℝ) := by linarith
            have hq3 : 0 ≤ (9125 / 1882 : ℝ) * a + (-2500 / 941 : ℝ) * m + (-5365 / 1882 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-400 / 73 : ℝ) * m + (184 / 73 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 73 : ℝ) * m + (-2583 / 949 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 73 : ℝ) * m + (1073 / 365 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ) := by linarith
            have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-285 / 1388 : ℝ) * a + (23525 / 4511 : ℝ) * b + (-1250 / 347 : ℝ) * m + (-136059 / 90220 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ) := by linarith
            have hq1 : 0 ≤ (-289 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (1153 / 365 : ℝ) := by linarith
            have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (76 / 73 : ℝ) * a + (-2662 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (1348 / 949 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (7225 / 1388 : ℝ) * a + (-475 / 347 : ℝ) * b + (1250 / 347 : ℝ) * m + (-5765 / 1388 : ℝ)
        ·
          have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
          have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-10925 / 14703 : ℝ) * b + (2500 / 1131 : ℝ) * m + (169847 / 49010 : ℝ) := by linarith
            have hq3 : 0 ≤ (-45625 / 14703 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (21525 / 9802 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs87 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (-57975 / 12233 : ℝ) * b + (2500 / 941 : ℝ) * m + (59375 / 24466 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
              have hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (10925 / 12233 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-509541 / 122330 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-152 / 73 : ℝ) * a + (-152 / 73 : ℝ) * b + (400 / 73 : ℝ) * m + (152 / 73 : ℝ) := by linarith
              have hq1 : 0 ≤ (76 / 73 : ℝ) * a + (4638 / 949 : ℝ) * b + (-200 / 73 : ℝ) * m + (-2375 / 949 : ℝ) := by linarith
              have hq2 : 0 ≤ (441 / 73 : ℝ) * a + (76 / 73 : ℝ) * b + (-200 / 73 : ℝ) * m + (-1548 / 365 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell2
