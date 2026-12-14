module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
noncomputable def vertices : Fin 7 → Fin 3 → ℝ := ![![(21 / 25 : ℝ), (18 / 25 : ℝ), (133 / 625 : ℝ)], ![(21 / 25 : ℝ), (18 / 25 : ℝ), (19 / 50 : ℝ)], ![(21 / 25 : ℝ), (21 / 25 : ℝ), (323 / 1250 : ℝ)], ![(21 / 25 : ℝ), (21 / 25 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (18 / 25 : ℝ), (171 / 625 : ℝ)], ![(1 : ℝ), (18 / 25 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (1 : ℝ), (19 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ))
    (hq1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ))
    (hq2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ))
    (hq3 : 0 ≤ (-325 / 66 : ℝ) * a + (-1250 / 209 : ℝ) * m + (141 / 22 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 44 : ℝ) * a + (-1250 / 209 : ℝ) * m + (205 / 44 : ℝ), (575 / 396 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (463 / 132 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (-125 / 18 : ℝ) * a + (25 / 3 : ℝ) * b + (-1 / 6 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ))
    (hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ))
    (hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ))
    (hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 36 : ℝ) * a + (-25 / 3 : ℝ) * b + (119 / 12 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (425 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-431 / 48 : ℝ), (-125 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (113 / 16 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ), (25 / 12 : ℝ) * a + (-7 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ))
    (hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ))
    (hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ))
    (hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (475 / 112 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-75 / 112 : ℝ), (75 / 112 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-75 / 112 : ℝ), (75 / 56 : ℝ) * a + (25 / 7 : ℝ) * b + (-219 / 56 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ))
    (hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-375 / 143 : ℝ) * b + (-1250 / 209 : ℝ) * m + (595 / 143 : ℝ), (-25 / 4 : ℝ) * a + (-175 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (2779 / 572 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (25 / 4 : ℝ) * a + (-50 / 13 : ℝ) * b + (-129 / 52 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ))
    (hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ))
    (hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (541 / 52 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ), (275 / 28 : ℝ) * a + (625 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-4075 / 364 : ℝ), (-25 / 7 : ℝ) * a + (-800 / 91 : ℝ) * b + (1250 / 133 : ℝ) * m + (667 / 91 : ℝ), (25 / 13 : ℝ) * b + (-18 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ))
    (hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ))
    (hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (10625 / 741 : ℝ) * m + (-425 / 78 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-6875 / 741 : ℝ) * m + (1525 / 156 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (25 / 4 : ℝ) * a + (1250 / 247 : ℝ) * m + (-373 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ))
    (hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (175 / 52 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-625 / 247 : ℝ) * m + (25 / 26 : ℝ), (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (625 / 1729 : ℝ) * m + (-1025 / 364 : ℝ), (25 / 7 : ℝ) * b + (3750 / 1729 : ℝ) * m + (-309 / 91 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ))
    (hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (-45 / 16 : ℝ) * a + (45 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ), (-95 / 16 : ℝ) * a + (-5 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (15 / 4 : ℝ) * a + (5 / 2 : ℝ) * b + (-21 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ))
    (hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ))
    (hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ))
    (hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-175 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (175 / 52 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (2325 / 364 : ℝ) * a + (-625 / 182 : ℝ) * b + (-625 / 1729 : ℝ) * m + (-1025 / 364 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (75 / 91 : ℝ) * a + (400 / 91 : ℝ) * b + (-3750 / 1729 : ℝ) * m + (-309 / 91 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ))
    (hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ))
    (hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ))
    (hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1075 / 78 : ℝ) * a + (-75 / 26 : ℝ) * b + (-10625 / 741 : ℝ) * m + (-425 / 78 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-2825 / 156 : ℝ) * a + (125 / 26 : ℝ) * b + (6875 / 741 : ℝ) * m + (1525 / 156 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (-25 / 26 : ℝ) * a + (-25 / 26 : ℝ) * b + (625 / 247 : ℝ) * m + (25 / 26 : ℝ), (425 / 52 : ℝ) * a + (25 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-373 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (18 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-325 / 66 : ℝ) * a + (-1250 / 209 : ℝ) * m + (141 / 22 : ℝ)
      ·
        have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
        have hq1 : 0 ≤ (-325 / 36 : ℝ) * a + (25 / 3 : ℝ) * b + (19 / 12 : ℝ) := by linarith
        have hq2 : 0 ≤ (-125 / 198 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 209 : ℝ) * m + (347 / 66 : ℝ) := by linarith
        have hq3 : 0 ≤ (-325 / 66 : ℝ) * a + (-1250 / 209 : ℝ) * m + (141 / 22 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ)
          ·
            have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
            have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
            have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
                ·
                  have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs14 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs17 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
          ·
            by_cases hs18 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
            ·
              have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
              have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
              have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
              have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs20 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs22 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ)
                ·
                  by_cases hs23 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
                  ·
                    have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                    have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs25 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs28 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs33 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
              ·
                have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs35 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs38 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)
      ·
        by_cases hs39 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
          have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
          have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs41 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
          ·
            by_cases hs42 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
            ·
              by_cases hs43 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
              ·
                have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
                have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
                have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
                have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
                  ·
                    by_cases hs48 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ)
                    ·
                      by_cases hs49 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
                      ·
                        have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                        have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                        exact tetra4 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs51 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                        ·
                          by_cases hs52 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                            exact tetra5 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs56 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                      ·
                        by_cases hs57 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                        ·
                          by_cases hs58 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                            exact tetra5 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs63 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                    ·
                      by_cases hs64 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                      ·
                        by_cases hs65 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs71 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
            ·
              have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
              have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs73 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
              ·
                by_cases hs74 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ)
                ·
                  have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs76 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                  ·
                    by_cases hs77 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs82 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
        ·
          by_cases hs83 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
          ·
            by_cases hs84 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
            ·
              have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
              have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
              have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
              have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs86 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs88 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs90 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                  ·
                    by_cases hs91 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs95 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
            ·
              have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs97 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
              ·
                have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
                have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs99 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
                ·
                  by_cases hs100 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ)
                  ·
                    by_cases hs101 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs103 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ)
                      ·
                        have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs105 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                        ·
                          have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs107 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                            have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                            have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                            have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs111 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ)
                  ·
                    by_cases hs112 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ)
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs114 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                      ·
                        have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs116 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                          have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                          have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                          have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs119 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs121 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                        have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                        have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                        have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs124 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs126 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
            ·
              have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs128 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ)
              ·
                have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs130 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs132 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ)
                  ·
                    by_cases hs133 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ)
                    ·
                      have hq0 : 0 ≤ (35 / 4 : ℝ) * a + (-35 / 4 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 16 : ℝ) * a + (15 / 16 : ℝ) * b + (625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-65 / 16 : ℝ) * a + (65 / 16 : ℝ) * b + (-625 / 76 : ℝ) * m + (25 / 8 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs135 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                        have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                        have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                        have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs138 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
                      have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
                      have hq1 : 0 ≤ (475 / 52 : ℝ) * a + (75 / 26 : ℝ) * b + (-1875 / 247 : ℝ) * m + (-423 / 52 : ℝ) := by linarith
                      have hq2 : 0 ≤ (575 / 39 : ℝ) * a + (-25 / 13 : ℝ) * b + (-12500 / 741 : ℝ) * m + (-250 / 39 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-2675 / 156 : ℝ) * a + (75 / 13 : ℝ) * b + (5000 / 741 : ℝ) * m + (1375 / 156 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs141 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ)
    ·
      by_cases hs142 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ)
      ·
        by_cases hs143 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ)
        ·
          have hq0 : 0 ≤ (175 / 12 : ℝ) * a + (-49 / 4 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 48 : ℝ) * a + (-25 / 8 : ℝ) * b + (625 / 76 : ℝ) * m + (141 / 16 : ℝ) := by linarith
          have hq2 : 0 ≤ (-50 / 9 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 3 : ℝ) := by linarith
          have hq3 : 0 ≤ (125 / 144 : ℝ) * a + (275 / 24 : ℝ) * b + (-625 / 76 : ℝ) * m + (-347 / 48 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs145 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs147 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ)
            ·
              have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
              have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
        exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs151 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)
      ·
        by_cases hs152 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
        ·
          by_cases hs153 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ)
          ·
            have hq0 : 0 ≤ (-175 / 16 : ℝ) * a + (175 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ) := by linarith
            have hq2 : 0 ≤ (125 / 56 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
            have hq3 : 0 ≤ (325 / 56 : ℝ) * a + (-1250 / 133 : ℝ) * m + (-125 / 56 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
          have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
          have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs157 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ)
        ·
          by_cases hs158 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ)
          ·
            have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-75 / 13 : ℝ) * b + (-57 / 52 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-450 / 143 : ℝ) * b + (1250 / 209 : ℝ) * m + (3571 / 572 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 11 : ℝ) * b + (-1250 / 209 : ℝ) * m + (61 / 11 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 7 : ℝ) * b + (625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs161 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ)
          ·
            have hq0 : 0 ≤ (175 / 13 : ℝ) * b + (-126 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 7 : ℝ) * a + (-75 / 7 : ℝ) * b + (1250 / 133 : ℝ) * m + (61 / 7 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-100 / 13 : ℝ) * b + (613 / 52 : ℝ) := by linarith
            have hq3 : 0 ≤ (275 / 28 : ℝ) * a + (450 / 91 : ℝ) * b + (-1250 / 133 : ℝ) * m + (-3571 / 364 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-175 / 26 : ℝ) * a + (-175 / 26 : ℝ) * b + (4375 / 247 : ℝ) * m + (175 / 26 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 14 : ℝ) * a + (75 / 14 : ℝ) * b + (-625 / 133 : ℝ) * m + (-61 / 14 : ℝ) := by linarith
            have hq2 : 0 ≤ (2675 / 364 : ℝ) * a + (-225 / 91 : ℝ) * b + (-5000 / 1729 : ℝ) * m + (-1375 / 364 : ℝ) := by linarith
            have hq3 : 0 ≤ (-125 / 52 : ℝ) * a + (50 / 13 : ℝ) * b + (-2500 / 247 : ℝ) * m + (125 / 52 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell7
