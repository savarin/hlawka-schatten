module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(2 / 5 : ℝ), (8 / 25 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (8 / 25 : ℝ), (1 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (13 / 20 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (13 / 20 : ℝ), (1 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ))
    (hq1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hq3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-3 : ℝ) * a + (-50 / 27 : ℝ) * m + (412 / 135 : ℝ), (29 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (67 / 270 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (-37 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-3 / 10 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ))
    (hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ))
    (hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ))
    (hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(13 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (37 / 10 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (-21 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-283 / 270 : ℝ), (-3 : ℝ) * a + (50 / 27 : ℝ) * m + (47 / 135 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ))
    (hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ))
    (hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (3 : ℝ) * a + (-50 / 27 : ℝ) * m + (-53 / 540 : ℝ), (17 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-1289 / 5940 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (49 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-1277 / 660 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ))
    (hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ))
    (hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (149 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-637 / 660 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-83 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (9011 / 5940 : ℝ), (3 : ℝ) * a + (50 / 27 : ℝ) * m + (-1513 / 540 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ))
    (hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-150 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3346 / 1107 : ℝ), (-4 : ℝ) * a + (50 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (1981 / 5535 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (4 : ℝ) * a + (-150 / 41 : ℝ) * b + (-88 / 205 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ))
    (hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 : ℝ) * a + (-150 / 41 : ℝ) * b + (773 / 205 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (4 : ℝ) * a + (50 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (-6301 / 5535 : ℝ), (-150 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (353 / 1107 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ), (50 / 41 : ℝ) * b + (-16 / 41 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ))
    (hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ))
    (hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-925 / 216 : ℝ) * m + (851 / 432 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (725 / 216 : ℝ) * m + (2281 / 2160 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (4 : ℝ) * a + (-25 / 18 : ℝ) * m + (-173 / 180 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ))
    (hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 : ℝ) * a + (-25 / 18 : ℝ) * m + (583 / 180 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-425 / 1782 : ℝ) * m + (-9277 / 17820 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (100 / 33 : ℝ) * b + (-1225 / 1782 : ℝ) * m + (-2329 / 3564 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ))
    (hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ))
    (hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (925 / 216 : ℝ) * m + (-925 / 216 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-725 / 216 : ℝ) * m + (6433 / 1080 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (4 : ℝ) * a + (25 / 18 : ℝ) * m + (-269 / 90 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ))
    (hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-4 : ℝ) * a + (25 / 18 : ℝ) * m + (109 / 90 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (425 / 1782 : ℝ) * m + (-7741 / 8910 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (100 / 33 : ℝ) * b + (1225 / 1782 : ℝ) * m + (-2953 / 1782 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ))
    (hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (-150 / 41 : ℝ) * a + (150 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ), (-114 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (101 / 135 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (14 / 41 : ℝ) * a + (150 / 41 : ℝ) * b + (-8 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ))
    (hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (-314 / 41 : ℝ) * a + (150 / 41 : ℝ) * b + (13 / 5 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (50 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (0 : ℝ), (214 / 41 : ℝ) * a + (-50 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ), (-150 / 41 : ℝ) * a + (150 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (8 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
      ·
        have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-41 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (1 / 10 : ℝ) := by linarith
        have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ) := by linarith
        have hq3 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
          ·
            have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by linarith
            have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs14 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs16 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs18 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs20 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs23 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
          ·
            by_cases hs24 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
              have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs26 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs28 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs30 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ)
                  ·
                    by_cases hs31 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs33 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs35 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                        ·
                          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs37 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs40 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs42 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs44 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs47 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs49 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs51 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs53 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs55 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs57 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs60 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ)
      ·
        by_cases hs61 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
        ·
          have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs63 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
          ·
            by_cases hs64 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ)
            ·
              by_cases hs65 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
                have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs67 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs69 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs71 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
                    ·
                      by_cases hs72 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ)
                      ·
                        by_cases hs73 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs75 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                          ·
                            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs77 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                            ·
                              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs79 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs82 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                        ·
                          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs84 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                          ·
                            by_cases hs85 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
                            ·
                              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs87 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                              ·
                                by_cases hs88 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                                  exact tetra8 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs92 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                            ·
                              by_cases hs93 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs97 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs99 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs101 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ)
                          ·
                            by_cases hs102 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs107 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
            ·
              by_cases hs108 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
                have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs110 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs112 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs114 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs116 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ)
                      ·
                        have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs118 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (-625 / 216 : ℝ) * m + (5933 / 1080 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (1025 / 216 : ℝ) * m + (-1025 / 216 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-36 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-8 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs122 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
        ·
          by_cases hs123 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
            have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs125 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
            ·
              by_cases hs126 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
                have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs129 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs131 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs133 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ)
                  ·
                    by_cases hs134 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs138 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
            have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs140 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs142 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs144 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ)
                ·
                  by_cases hs145 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-33 / 2 : ℝ) * a + (25 / 2 : ℝ) * b + (625 / 216 : ℝ) * m + (2741 / 2160 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 2 : ℝ) * a + (-25 / 2 : ℝ) * b + (-1025 / 216 : ℝ) * m + (943 / 432 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * a + (-400 / 41 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-364 / 41 : ℝ) * a + (200 / 41 : ℝ) * b + (13 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs149 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ)
    ·
      by_cases hs150 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ)
      ·
        by_cases hs151 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
        ·
          have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
          have hq2 : 0 ≤ (9 / 4 : ℝ) * a + (-25 / 2 : ℝ) * b + (41 / 10 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 2 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs153 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs155 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
            ·
              by_cases hs156 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ)
              ·
                by_cases hs157 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ)
                ·
                  have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
                  have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs159 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs162 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
        have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (1025 / 891 : ℝ) * m + (-1889 / 891 : ℝ) := by linarith
        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
        have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (625 / 891 : ℝ) * m + (-5933 / 4455 : ℝ) := by linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs167 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ)
      ·
        by_cases hs168 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ)
        ·
          have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (82 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-853 / 330 : ℝ) := by linarith
          have hq2 : 0 ≤ (50 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (50 / 27 : ℝ) * m + (-515 / 594 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs170 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ) := by linarith
            have hq2 : 0 ≤ (182 / 33 : ℝ) * a + (-100 / 33 : ℝ) * b + (-533 / 330 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 33 : ℝ) * a + (100 / 33 : ℝ) * b + (-50 / 27 : ℝ) * m + (515 / 594 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs173 : 0 ≤ (4 : ℝ) * a + (50 / 27 : ℝ) * m + (-466 / 135 : ℝ)
        ·
          have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
          have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs175 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (-200 / 41 : ℝ) * b + (-8 / 205 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 27 : ℝ) * m + (101 / 135 : ℝ) := by linarith
            have hq3 : 0 ≤ (-200 / 41 : ℝ) * b + (-50 / 27 : ℝ) * m + (3778 / 1107 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs177 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 41 : ℝ) * b + (-128 / 41 : ℝ) := by linarith
              have hq1 : 0 ≤ (-200 / 41 : ℝ) * b + (50 / 27 : ℝ) * m + (785 / 1107 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-200 / 41 : ℝ) * b + (853 / 205 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-50 / 27 : ℝ) * m + (-101 / 135 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 33 : ℝ) * b + (-1025 / 891 : ℝ) * m + (-785 / 1782 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (-50 / 27 : ℝ) * m + (466 / 135 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-100 / 33 : ℝ) * b + (-625 / 891 : ℝ) * m + (-2741 / 8910 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell17
