module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(21 / 25 : ℝ), (2 / 25 : ℝ), (2 / 25 : ℝ)], ![(21 / 25 : ℝ), (4 / 25 : ℝ), (0 : ℝ)], ![(21 / 25 : ℝ), (6 / 25 : ℝ), (19 / 625 : ℝ)], ![(21 / 25 : ℝ), (6 / 25 : ℝ), (6 / 25 : ℝ)], ![(1 : ℝ), (2 / 25 : ℝ), (2 / 25 : ℝ)], ![(1 : ℝ), (8 / 69 : ℝ), (76 / 1725 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (57 / 625 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (6 / 25 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (82 / 25 : ℝ))
    (hq2 : 0 ≤ (-617 / 276 : ℝ) * a + (-75 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (7769 / 2300 : ℝ))
    (hq3 : 0 ≤ (-1591 / 276 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (11137 / 2300 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-743 / 1104 : ℝ) * a + (-75 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (19001 / 9200 : ℝ), (-4639 / 1104 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (32473 / 9200 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-47 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (787 / 400 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ))
    (hq2 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ))
    (hq3 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-9575 / 1104 : ℝ) * a + (-25 / 2 : ℝ) * b + (3785 / 368 : ℝ), (719575 / 144624 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-311881 / 48208 : ℝ), (-8625 / 2096 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (7853 / 2096 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ))
    (hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ))
    (hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-3171 / 496 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (3915 / 496 : ℝ), (5589 / 496 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-5589 / 496 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (47 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-55 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ))
    (hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ))
    (hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (8625 / 1712 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-5313 / 1712 : ℝ), (230425 / 159216 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-379225 / 159216 : ℝ), (1975 / 1488 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1975 / 1488 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ))
    (hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (975425 / 118424 : ℝ) * b + (-625 / 131 : ℝ) * m + (-49251 / 59212 : ℝ), (-25 / 4 : ℝ) * a + (-523475 / 118424 : ℝ) * b + (625 / 131 : ℝ) * m + (91273 / 14803 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (25 / 4 : ℝ) * a + (5175 / 904 : ℝ) * b + (-1497 / 226 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ))
    (hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ))
    (hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-25 / 4 : ℝ) * a + (5175 / 904 : ℝ) * b + (551 / 113 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (-1725 / 904 : ℝ) * b + (207 / 452 : ℝ), (3275 / 372 : ℝ) * a + (137075 / 84072 : ℝ) * b + (-625 / 93 : ℝ) * m + (-79681 / 10509 : ℝ), (-475 / 186 : ℝ) * a + (183775 / 84072 : ℝ) * b + (625 / 93 : ℝ) * m + (59533 / 42036 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ))
    (hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-257225 / 25456 : ℝ) * b + (98125 / 25456 : ℝ) * m + (3 / 2 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (-25 / 4 : ℝ) * a + (170975 / 25456 : ℝ) * b + (-11875 / 25456 : ℝ) * m + (19 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-129375 / 25456 : ℝ) * b + (129375 / 25456 : ℝ) * m + (-21 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-129375 / 25456 : ℝ) * b + (129375 / 25456 : ℝ) * m + (25 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-84725 / 25456 : ℝ) * b + (-74375 / 25456 : ℝ) * m + (-19 / 4 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (43125 / 25456 : ℝ) * b + (-43125 / 25456 : ℝ) * m + (0 : ℝ), (-1525 / 25456 : ℝ) * b + (160625 / 25456 : ℝ) * m + (-1 / 2 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ))
    (hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-218675 / 39744 : ℝ) * b + (278125 / 39744 : ℝ) * m + (60911 / 9936 : ℝ), (132425 / 39744 : ℝ) * b + (-364375 / 39744 : ℝ) * m + (4639 / 9936 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (25 / 4 : ℝ) * a + (-625 / 192 : ℝ) * b + (-625 / 192 : ℝ) * m + (-227 / 48 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ))
    (hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ))
    (hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (-25 / 4 : ℝ) * a + (-625 / 192 : ℝ) * b + (-625 / 192 : ℝ) * m + (325 / 48 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (-475 / 62 : ℝ) * a + (-319925 / 17856 : ℝ) * b + (176875 / 17856 : ℝ) * m + (41525 / 4464 : ℝ), (1725 / 124 : ℝ) * a + (93725 / 5952 : ℝ) * b + (-71875 / 5952 : ℝ) * m + (-21137 / 1488 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ), (625 / 576 : ℝ) * b + (625 / 576 : ℝ) * m + (-25 / 144 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ))
    (hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ))
    (hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ))
    (hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-875 / 216 : ℝ) * a + (475 / 216 : ℝ) * b + (-625 / 108 : ℝ) * m + (875 / 216 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (104075 / 23112 : ℝ) * a + (-175375 / 23112 : ℝ) * b + (-14375 / 11556 : ℝ) * m + (-59363 / 23112 : ℝ), (222775 / 69336 : ℝ) * a + (627775 / 69336 : ℝ) * b + (-90625 / 34668 : ℝ) * m + (-287575 / 69336 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ))
    (hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ))
    (hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ))
    (hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (181925 / 44712 : ℝ) * a + (-376975 / 44712 : ℝ) * b + (-239375 / 22356 : ℝ) * m + (-47789 / 44712 : ℝ), (-395825 / 44712 : ℝ) * a + (442525 / 44712 : ℝ) * b + (153125 / 22356 : ℝ) * m + (261689 / 44712 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ), (1825 / 216 : ℝ) * a + (475 / 216 : ℝ) * b + (-625 / 108 : ℝ) * m + (-1609 / 216 : ℝ), (-475 / 648 : ℝ) * a + (-475 / 648 : ℝ) * b + (625 / 324 : ℝ) * m + (475 / 648 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-6 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (82 / 25 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-617 / 276 : ℝ) * a + (-75 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (7769 / 2300 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-1591 / 276 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (11137 / 2300 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (-9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (82 / 25 : ℝ) := by linarith
        have hq2 : 0 ≤ (-617 / 276 : ℝ) * a + (-75 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (7769 / 2300 : ℝ) := by linarith
        have hq3 : 0 ≤ (-1591 / 276 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (11137 / 2300 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ) := by linarith
            have hq2 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ) := by linarith
            have hq3 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
            ·
              by_cases hs9 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
                have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs11 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
                ·
                  by_cases hs12 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                    have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs14 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
                    ·
                      by_cases hs15 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                        have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                        exact tetra4 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs17 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ)
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs19 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs22 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ)
                      ·
                        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs24 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs28 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
              ·
                by_cases hs29 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
                ·
                  by_cases hs30 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                    have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs32 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                      have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs34 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                      ·
                        by_cases hs35 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ)
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs37 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs40 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs44 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                  have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs46 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs48 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs51 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
            have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs53 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
            ·
              by_cases hs54 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs56 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
                ·
                  by_cases hs57 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                    have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs59 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ)
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs61 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                      ·
                        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
              have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs66 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ)
      ·
        by_cases hs67 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ) := by linarith
          have hq3 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs69 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
          ·
            by_cases hs70 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ)
            ·
              by_cases hs71 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
                have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
                have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs73 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
                ·
                  by_cases hs74 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                    have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs76 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
                    ·
                      by_cases hs77 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                        have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                        exact tetra4 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs79 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ)
                        ·
                          have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs81 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs85 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                    have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs88 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
              ·
                by_cases hs89 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                  have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                  have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs91 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                    have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs94 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                  have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs97 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
              have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
              have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs99 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs102 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
        ·
          by_cases hs103 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ)
          ·
            by_cases hs104 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
              have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs107 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
            ·
              by_cases hs108 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs111 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs113 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                  have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs116 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
            have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
            have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs118 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
            ·
              by_cases hs119 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs121 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                  have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
              have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
              have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
              have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs125 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ)
    ·
      by_cases hs126 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ)
      ·
        by_cases hs127 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2975 / 524 : ℝ) * a + (-475 / 262 : ℝ) * b + (625 / 131 : ℝ) * m + (2651 / 524 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2825 / 276 : ℝ) * a + (-25 / 2 : ℝ) * b + (1067 / 92 : ℝ) := by linarith
          have hq3 : 0 ≤ (30850 / 9039 : ℝ) * a + (1875 / 131 : ℝ) * b + (-625 / 131 : ℝ) * m + (-15538 / 3013 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs129 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
          ·
            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs131 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
            ·
              by_cases hs132 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
                have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
                have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs134 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                  have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs136 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs138 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs140 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                      ·
                        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                        have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs143 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
                have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs145 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
                ·
                  have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs147 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
                  ·
                    by_cases hs148 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs150 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                      ·
                        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                        have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                    have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs155 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ)
      ·
        by_cases hs156 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ)
        ·
          by_cases hs157 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (9 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 8 : ℝ) * m + (-5 : ℝ) := by linarith
            have hq2 : 0 ≤ (-599 / 124 : ℝ) * a + (-4225 / 248 : ℝ) * b + (2675 / 248 : ℝ) * m + (785 / 124 : ℝ) := by linarith
            have hq3 : 0 ≤ (1591 / 124 : ℝ) * a + (1725 / 124 : ℝ) * b + (-1725 / 124 : ℝ) * m + (-1591 / 124 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs160 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
          ·
            by_cases hs161 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
              have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
              have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
              have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs164 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
            ·
              have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
              have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs166 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs168 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                  have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                  have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs170 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs172 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                      have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs174 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                        have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs176 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                          have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                          have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                          have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs179 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ)
        ·
          by_cases hs180 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ)
          ·
            have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (1075 / 372 : ℝ) * a + (-475 / 186 : ℝ) * b + (625 / 93 : ℝ) * m + (-1075 / 372 : ℝ) := by linarith
            have hq2 : 0 ≤ (2825 / 428 : ℝ) * a + (-1725 / 214 : ℝ) * b + (-1997 / 428 : ℝ) := by linarith
            have hq3 : 0 ≤ (29950 / 9951 : ℝ) * a + (105625 / 9951 : ℝ) * b + (-625 / 93 : ℝ) * m + (-39250 / 9951 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs182 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
            ·
              have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
              have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs184 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs186 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs188 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs190 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                      have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                      have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs193 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ)
          ·
            by_cases hs194 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ)
            ·
              have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (-3201 / 452 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-74375 / 29606 : ℝ) * b + (625 / 131 : ℝ) * m + (337975 / 59212 : ℝ) := by linarith
              have hq3 : 0 ≤ (150175 / 14803 : ℝ) * b + (-625 / 131 : ℝ) * m + (-19092 / 14803 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs196 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
              ·
                have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs198 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
                ·
                  by_cases hs199 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs201 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                    ·
                      have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs203 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                        have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs205 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                        ·
                          have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                          have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                          have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                          have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs208 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs210 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                      have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs212 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                        have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs214 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                          have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                          have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                          have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs217 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ)
            ·
              have hq0 : 0 ≤ (-1725 / 113 : ℝ) * b + (414 / 113 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (43025 / 10509 : ℝ) * b + (625 / 93 : ℝ) * m + (20141 / 21018 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (1725 / 226 : ℝ) * b + (1997 / 452 : ℝ) := by linarith
              have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (74375 / 21018 : ℝ) * b + (-625 / 93 : ℝ) * m + (-337975 / 42036 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs219 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ)
              ·
                by_cases hs220 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ)
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (63925 / 12728 : ℝ) * b + (15625 / 12728 : ℝ) * m + (19 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-150175 / 12728 : ℝ) * b + (70625 / 12728 : ℝ) * m + (3 / 2 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs222 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                  ·
                    have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs224 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                      have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs226 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                        have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                        have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                        have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs229 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ)
                ·
                  have hq0 : 0 ≤ (43125 / 3182 : ℝ) * b + (-43125 / 3182 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-22325 / 12728 : ℝ) * b + (101875 / 12728 : ℝ) * m + (-1 / 2 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-43125 / 6364 : ℝ) * b + (43125 / 6364 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-63925 / 12728 : ℝ) * b + (-15625 / 12728 : ℝ) * m + (-19 / 4 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs231 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (-41 / 9 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-32725 / 4968 : ℝ) * b + (29375 / 4968 : ℝ) * m + (15659 / 2484 : ℝ) := by linarith
                    have hq3 : 0 ≤ (22325 / 9936 : ℝ) * b + (-101875 / 9936 : ℝ) * m + (1591 / 2484 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs233 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 72 : ℝ) * b + (625 / 72 : ℝ) * m + (-25 / 18 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 62 : ℝ) * a + (-9425 / 496 : ℝ) * b + (4375 / 496 : ℝ) * m + (1175 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-625 / 144 : ℝ) * b + (-625 / 144 : ℝ) * m + (125 / 18 : ℝ) := by linarith
                      have hq3 : 0 ≤ (1725 / 124 : ℝ) * a + (32725 / 2232 : ℝ) * b + (-29375 / 2232 : ℝ) * m + (-15659 / 1116 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs235 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                        have hq1 : 0 ≤ (3800 / 963 : ℝ) * a + (9425 / 963 : ℝ) * b + (-4375 / 963 : ℝ) * m + (-4700 / 963 : ℝ) := by linarith
                        have hq2 : 0 ≤ (181525 / 34668 : ℝ) * a + (-118825 / 17334 : ℝ) * b + (-27500 / 8667 : ℝ) * m + (-114457 / 34668 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1075 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (1075 / 324 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-475 / 81 : ℝ) * a + (-475 / 81 : ℝ) * b + (1250 / 81 : ℝ) * m + (475 / 81 : ℝ) := by linarith
                        have hq1 : 0 ≤ (2975 / 324 : ℝ) * a + (475 / 162 : ℝ) * b + (-625 / 81 : ℝ) * m + (-2651 / 324 : ℝ) := by linarith
                        have hq2 : 0 ≤ (53675 / 11178 : ℝ) * a + (-43025 / 5589 : ℝ) * b + (-70625 / 5589 : ℝ) * m + (-20141 / 11178 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-181525 / 22356 : ℝ) * a + (118825 / 11178 : ℝ) * b + (27500 / 5589 : ℝ) * m + (114457 / 22356 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell4
