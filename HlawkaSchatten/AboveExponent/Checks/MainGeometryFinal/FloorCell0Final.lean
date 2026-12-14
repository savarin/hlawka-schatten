module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)], ![(19 / 50 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)], ![(16 / 25 : ℝ), (9 / 50 : ℝ), (9 / 50 : ℝ)], ![(16 / 25 : ℝ), (9 / 25 : ℝ), (0 : ℝ)], ![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (133 / 1250 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (19 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ))
    (hq1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ))
    (hq2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ))
    (hq3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (4051 / 530 : ℝ) * a + (-5 : ℝ) * m + (-39641 / 13250 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-4321 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (57211 / 13250 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (402 / 53 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-6432 / 1325 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ))
    (hq1 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ))
    (hq2 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ))
    (hq3 : 0 ≤ (46423 / 15741 : ℝ) * a + (500 / 297 : ℝ) * b + (-1150 / 297 : ℝ) * m + (-587743 / 393525 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (32111 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-60626 / 393525 : ℝ), (24148 / 15741 : ℝ) * a + (500 / 297 : ℝ) * b + (-1150 / 297 : ℝ) * m + (-231343 / 393525 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (6124 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-121834 / 43725 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ))
    (hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ))
    (hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ))
    (hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (2675 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-864 / 371 : ℝ), (-75 / 53 : ℝ) * a + (48 / 53 : ℝ), (-859375 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (323425 / 126882 : ℝ), (120325 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-67945 / 18126 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ))
    (hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ))
    (hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-50 / 13 : ℝ) * a + (83750 / 62413 : ℝ) * m + (121807 / 62413 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (138750 / 62413 : ℝ) * m + (-52725 / 62413 : ℝ), (-3750 / 4801 : ℝ) * m + (1425 / 4801 : ℝ), (50 / 13 : ℝ) * b + (21250 / 62413 : ℝ) * m + (-7638 / 4801 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ))
    (hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ))
    (hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4626 / 175 : ℝ) * a + (4626 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ), (4689 / 175 : ℝ) * a + (-69707 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (-134 / 25 : ℝ) * a + (2992 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ))
    (hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ))
    (hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-22456 / 6875 : ℝ) * a + (-1294 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (-38057 / 20625 : ℝ) * a + (46807 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (92 / 825 : ℝ) * a + (2408 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ))
    (hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ))
    (hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (-235 / 21 : ℝ) * a + (85 / 21 : ℝ) * b + (32 / 7 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ), (3525 / 266 : ℝ) * a + (-7975 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ), (-805 / 114 : ℝ) * a + (1465 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ))
    (hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ))
    (hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-77100 / 4823 : ℝ) * b + (-3750 / 689 : ℝ) * m + (57 / 7 : ℝ), (-50 / 13 : ℝ) * a + (3485350 / 188097 : ℝ) * b + (181250 / 26871 : ℝ) * m + (-50 / 7 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (50 / 13 : ℝ) * a + (-149600 / 26871 : ℝ) * b + (46250 / 26871 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ))
    (hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ))
    (hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 23 : ℝ) * a + (-12500 / 15847 : ℝ) * b + (12500 / 15847 : ℝ) * m + (48 / 23 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (35 / 46 : ℝ) * a + (-46610 / 15847 : ℝ) * b + (-32625 / 15847 : ℝ) * m + (65 / 46 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (5 / 2 : ℝ) * a + (1460 / 2067 : ℝ) * b + (8875 / 2067 : ℝ) * m + (-5 / 2 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ), (1250 / 2067 : ℝ) * b + (-1250 / 2067 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ))
    (hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ))
    (hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ))
    (hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-62075 / 15203 : ℝ) * a + (-12500 / 15203 : ℝ) * b + (-12500 / 15203 : ℝ) * m + (44228 / 15203 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (437350 / 136827 : ℝ) * a + (-388900 / 136827 : ℝ) * b + (41250 / 15203 : ℝ) * m + (-139900 / 136827 : ℝ), (-13475 / 5949 : ℝ) * a + (3050 / 5949 : ℝ) * b + (-10000 / 1983 : ℝ) * m + (13475 / 5949 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ))
    (hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ))
    (hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ))
    (hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1783 / 661 : ℝ) * a + (-1783 / 661 : ℝ) * b + (200 / 661 : ℝ) * m + (1783 / 661 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (-33382 / 13881 : ℝ) * a + (65768 / 13881 : ℝ) * b + (-25450 / 13881 : ℝ) * m + (-2312 / 13881 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (9025 / 4627 : ℝ) * a + (-24025 / 4627 : ℝ) * b + (-7500 / 4627 : ℝ) * m + (7500 / 4627 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ), (1250 / 1983 : ℝ) * a + (1250 / 1983 : ℝ) * b + (1250 / 1983 : ℝ) * m + (-1250 / 1983 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ))
    (hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ))
    (hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ))
    (hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 2282 : ℝ) * a + (-475 / 2282 : ℝ) * b + (625 / 1141 : ℝ) * m + (475 / 2282 : ℝ), (-475 / 2282 : ℝ) * a + (-475 / 2282 : ℝ) * b + (625 / 1141 : ℝ) * m + (475 / 2282 : ℝ), (-301925 / 47922 : ℝ) * a + (40375 / 47922 : ℝ) * b + (-53125 / 23961 : ℝ) * m + (178697 / 47922 : ℝ), (-475 / 2282 : ℝ) * a + (-475 / 2282 : ℝ) * b + (625 / 1141 : ℝ) * m + (475 / 2282 : ℝ), (32800 / 7987 : ℝ) * a + (-24250 / 7987 : ℝ) * b + (-11250 / 7987 : ℝ) * m + (-4275 / 7987 : ℝ), (-475 / 2282 : ℝ) * a + (-475 / 2282 : ℝ) * b + (625 / 1141 : ℝ) * m + (475 / 2282 : ℝ), (77500 / 23961 : ℝ) * a + (77500 / 23961 : ℝ) * b + (21250 / 23961 : ℝ) * m + (-77500 / 23961 : ℝ), (-475 / 2282 : ℝ) * a + (-475 / 2282 : ℝ) * b + (625 / 1141 : ℝ) * m + (475 / 2282 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-16 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ)
      ·
        have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
        have hq1 : 0 ≤ (9 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (-144 / 25 : ℝ) := by linarith
        have hq2 : 0 ≤ (-3571 / 530 : ℝ) * a + (-50 / 13 : ℝ) * b + (115 / 13 : ℝ) * m + (45211 / 13250 : ℝ) := by linarith
        have hq3 : 0 ≤ (4801 / 530 : ℝ) * a + (-5 : ℝ) * m + (-51641 / 13250 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ)
        ·
          have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
          have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
          have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
          have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
          exact tetra3 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
            ·
              have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
              have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
              have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
              have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ)
              ·
                have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
            have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
            have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs16 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ)
      ·
        by_cases hs17 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ)
        ·
          have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
          have hq1 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ) := by linarith
          have hq2 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ) := by linarith
          have hq3 : 0 ≤ (46423 / 15741 : ℝ) * a + (500 / 297 : ℝ) * b + (-1150 / 297 : ℝ) * m + (-587743 / 393525 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs19 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
          ·
            by_cases hs20 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
            ·
              have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
              have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
              have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
              have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs22 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs24 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs26 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs29 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
            ·
              by_cases hs30 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs32 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs34 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
                  ·
                    by_cases hs35 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs37 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                      ·
                        have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                        have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                        have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                    have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                    have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
              have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
              have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
              have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs42 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
        ·
          have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
          have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
          have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
          have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs44 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
          ·
            by_cases hs45 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
              have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
              have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs47 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs49 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
                ·
                  by_cases hs50 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs52 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                    ·
                      have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                      have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                      have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs55 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                    have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs57 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs59 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                        have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs61 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                          have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs63 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                            have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                            have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                            have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs66 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)
            ·
              by_cases hs67 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs69 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs71 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                    have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs73 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ)
                    ·
                      by_cases hs74 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs76 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                          have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs78 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                            have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs80 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ)
                            ·
                              have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                              have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                              have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                              have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs83 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                        have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs85 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                          have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs87 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                            have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                            have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                            have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs90 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs92 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs94 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs96 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                      have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs98 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                        have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs100 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                          have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-1900 / 1141 : ℝ) * a + (-1900 / 1141 : ℝ) * b + (5000 / 1141 : ℝ) * m + (1900 / 1141 : ℝ) := by linarith
                          have hq1 : 0 ≤ (164975 / 47922 : ℝ) * a + (164975 / 47922 : ℝ) * b + (8125 / 23961 : ℝ) * m + (-164975 / 47922 : ℝ) := by linarith
                          have hq2 : 0 ≤ (68925 / 15974 : ℝ) * a + (-45175 / 15974 : ℝ) * b + (-15625 / 7987 : ℝ) * m + (-11875 / 15974 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-145975 / 23961 : ℝ) * a + (25175 / 23961 : ℝ) * b + (-66250 / 23961 : ℝ) * m + (84361 / 23961 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs103 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ)
    ·
      by_cases hs104 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ)
      ·
        by_cases hs105 : 0 ≤ (46423 / 15741 : ℝ) * a + (500 / 297 : ℝ) * b + (-1150 / 297 : ℝ) * m + (-587743 / 393525 : ℝ)
        ·
          have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
          have hq1 : 0 ≤ (8599 / 1749 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-161434 / 43725 : ℝ) := by linarith
          have hq2 : 0 ≤ (54386 / 15741 : ℝ) * a + (-950 / 297 : ℝ) * b + (700 / 297 : ℝ) * m + (-417026 / 393525 : ℝ) := by linarith
          have hq3 : 0 ≤ (46423 / 15741 : ℝ) * a + (500 / 297 : ℝ) * b + (-1150 / 297 : ℝ) * m + (-587743 / 393525 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs107 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
          ·
            by_cases hs108 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ)
            ·
              have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
              have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
              have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
              have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs110 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
              ·
                have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs112 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs114 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs116 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                    ·
                      by_cases hs117 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs119 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                          have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs122 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                        have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs125 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
              have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs128 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
        ·
          by_cases hs129 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
          ·
            have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
            have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
            have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
            have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs131 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
              have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs133 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs136 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs138 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
              have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
              have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs141 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ)
      ·
        by_cases hs142 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ)
        ·
          by_cases hs143 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ)
          ·
            have hq0 : 0 ≤ (-600 / 53 : ℝ) * a + (384 / 53 : ℝ) := by linarith
            have hq1 : 0 ≤ (145975 / 18126 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (-84361 / 18126 : ℝ) := by linarith
            have hq2 : 0 ≤ (3200 / 371 : ℝ) * a + (-25 / 7 : ℝ) * b + (-1200 / 371 : ℝ) := by linarith
            have hq3 : 0 ≤ (-679825 / 126882 : ℝ) * a + (625 / 126 : ℝ) * b + (-625 / 171 : ℝ) * m + (208513 / 126882 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs145 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
            ·
              have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
              have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs147 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
                have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs149 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs151 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
                  ·
                    by_cases hs152 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ)
                    ·
                      by_cases hs153 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ)
                      ·
                        have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs155 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                          have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs158 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                        have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs161 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs163 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                        have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                        have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs166 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs168 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs170 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs172 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs174 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                    have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs177 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ)
        ·
          by_cases hs178 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ)
          ·
            have hq0 : 0 ≤ (-30000 / 4801 : ℝ) * m + (11400 / 4801 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (70000 / 62413 : ℝ) * m + (-9063 / 4801 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (132500 / 62413 : ℝ) * m + (103282 / 62413 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (187500 / 62413 : ℝ) * m + (-71250 / 62413 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs180 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
              have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
              have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs183 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ)
          ·
            by_cases hs184 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ)
            ·
              have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-159 / 25 : ℝ) * a + (3317 / 325 : ℝ) * b + (-50 / 13 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (4514 / 175 : ℝ) * a + (-67432 / 2275 : ℝ) * b + (2300 / 91 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4801 / 175 : ℝ) * a + (4801 / 175 : ℝ) * b + (-150 / 7 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs186 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-29331 / 6875 : ℝ) * a + (5581 / 6875 : ℝ) * b + (14 / 11 : ℝ) * m + (19 / 11 : ℝ) := by linarith
                have hq3 : 0 ≤ (-58682 / 20625 : ℝ) * a + (67432 / 20625 : ℝ) * b + (-92 / 33 : ℝ) * m + (26 / 33 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs189 : 0 ≤ (-733 / 825 : ℝ) * a + (3233 / 825 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
              have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
              have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs191 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ)
              ·
                by_cases hs192 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ)
                ·
                  have hq0 : 0 ≤ (8 : ℝ) * a + (-8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-919 / 114 : ℝ) * a + (1807 / 342 : ℝ) * b + (625 / 171 : ℝ) * m + (25 / 18 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-256 / 21 : ℝ) * a + (106 / 21 : ℝ) * b + (32 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3259 / 266 : ℝ) * a + (-5581 / 2394 : ℝ) * b + (-625 / 171 : ℝ) * m + (-625 / 126 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs194 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs196 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                      have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs198 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                        have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                        have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs201 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (-165850 / 26871 : ℝ) * b + (62500 / 26871 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 13 : ℝ) * a + (3371600 / 188097 : ℝ) * b + (197500 / 26871 : ℝ) * m + (-50 / 7 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-240050 / 14469 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (57 / 7 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs203 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 2067 : ℝ) * b + (-10000 / 2067 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (70 / 689 : ℝ) * b + (3375 / 689 : ℝ) * m + (-5 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-75 / 23 : ℝ) * a + (-1250 / 897 : ℝ) * b + (1250 / 897 : ℝ) * m + (48 / 23 : ℝ) := by linarith
                    have hq3 : 0 ≤ (35 / 46 : ℝ) * a + (-168580 / 47541 : ℝ) * b + (-69125 / 47541 : ℝ) * m + (65 / 46 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs205 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-214975 / 45609 : ℝ) * a + (-66250 / 45609 : ℝ) * b + (-66250 / 45609 : ℝ) * m + (161434 / 45609 : ℝ) := by linarith
                      have hq2 : 0 ≤ (351100 / 136827 : ℝ) * a + (-475150 / 136827 : ℝ) * b + (95000 / 45609 : ℝ) * m + (-53650 / 136827 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-17225 / 5949 : ℝ) * a + (-700 / 5949 : ℝ) * b + (-3750 / 661 : ℝ) * m + (17225 / 5949 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10000 / 1983 : ℝ) * a + (10000 / 1983 : ℝ) * b + (10000 / 1983 : ℝ) * m + (-10000 / 1983 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-6599 / 1983 : ℝ) * a + (-6599 / 1983 : ℝ) * b + (-650 / 1983 : ℝ) * m + (6599 / 1983 : ℝ) := by linarith
                      have hq2 : 0 ≤ (18325 / 13881 : ℝ) * a + (-80825 / 13881 : ℝ) * b + (-31250 / 13881 : ℝ) * m + (31250 / 13881 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-14044 / 4627 : ℝ) * a + (19006 / 4627 : ℝ) * b + (-11400 / 4627 : ℝ) * m + (2146 / 4627 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell0
