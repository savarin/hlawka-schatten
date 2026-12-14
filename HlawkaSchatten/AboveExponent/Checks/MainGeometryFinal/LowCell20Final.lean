module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(13 / 20 : ℝ), (13 / 25 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (13 / 25 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (13 / 20 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (13 / 20 : ℝ), (1 : ℝ)], ![(1 : ℝ), (13 / 25 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (13 / 25 : ℝ), (1 : ℝ)], ![(1 : ℝ), (1 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (1 : ℝ), (1 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ))
    (hq2 : 0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ))
    (hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-15 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (2453 / 756 : ℝ), (415 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (139 / 756 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (-545 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-3 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hq2 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ))
    (hq3 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(155 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (109 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (-285 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-841 / 756 : ℝ), (-15 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (409 / 756 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ), (5 / 7 : ℝ) * a + (-13 / 28 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ))
    (hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (15 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-55 / 189 : ℝ), (55 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-145 / 1512 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (185 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-367 / 168 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ))
    (hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ))
    (hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (535 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-185 / 168 : ℝ), (-5 / 7 : ℝ) * a + (5 / 7 : ℝ), (-295 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (2305 / 1512 : ℝ), (15 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-566 / 189 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-150 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5156 / 1647 : ℝ), (-20 / 7 : ℝ) * a + (50 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (6676 / 11529 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (20 / 7 : ℝ) * a + (-150 / 61 : ℝ) * b + (-247 / 427 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ))
    (hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-20 / 7 : ℝ) * a + (-150 / 61 : ℝ) * b + (1766 / 427 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (20 / 7 : ℝ) * a + (50 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16504 / 11529 : ℝ), (-150 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (703 / 1647 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ), (50 / 61 : ℝ) * b + (-26 / 61 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ))
    (hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ))
    (hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-2725 / 702 : ℝ) * m + (2507 / 1404 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (2075 / 702 : ℝ) * m + (14717 / 9828 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (20 / 7 : ℝ) * a + (-25 / 18 : ℝ) * m + (-307 / 252 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ))
    (hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-20 / 7 : ℝ) * a + (-25 / 18 : ℝ) * m + (881 / 252 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-275 / 1296 : ℝ) * m + (-12269 / 18144 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ), (25 / 12 : ℝ) * b + (-925 / 1296 : ℝ) * m + (-1957 / 2592 : ℝ), (25 / 54 : ℝ) * m + (-23 / 108 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ))
    (hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ))
    (hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (2725 / 702 : ℝ) * m + (-2725 / 702 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-2075 / 702 : ℝ) * m + (28565 / 4914 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (20 / 7 : ℝ) * a + (25 / 18 : ℝ) * m + (-409 / 126 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ))
    (hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-20 / 7 : ℝ) * a + (25 / 18 : ℝ) * m + (185 / 126 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (275 / 1296 : ℝ) * m + (-8945 / 9072 : ℝ), (-25 / 54 : ℝ) * m + (25 / 54 : ℝ), (25 / 12 : ℝ) * b + (925 / 1296 : ℝ) * m + (-2329 / 1296 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ))
    (hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (-150 / 61 : ℝ) * a + (150 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ), (-870 / 427 : ℝ) * a + (-50 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (190 / 189 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (170 / 427 : ℝ) * a + (150 / 61 : ℝ) * b + (-13 / 7 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ))
    (hq2 : 0 ≤ (-2620 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (20 / 7 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (-2270 / 427 : ℝ) * a + (150 / 61 : ℝ) * b + (20 / 7 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (50 / 61 : ℝ) * a + (-50 / 61 : ℝ) * b + (0 : ℝ), (1570 / 427 : ℝ) * a + (-50 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ), (-150 / 61 : ℝ) * a + (150 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (13 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ)
      ·
        have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
        have hq1 : 0 ≤ (-610 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (5 / 14 : ℝ) := by linarith
        have hq2 : 0 ≤ (50 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (50 / 27 : ℝ) * m + (35 / 54 : ℝ) := by linarith
        have hq3 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
          ·
            have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
            have hq2 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs14 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs16 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs18 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs20 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                          have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs23 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
          ·
            by_cases hs24 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by linarith
              have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs26 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs28 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs30 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ)
                  ·
                    by_cases hs31 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                    ·
                      have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs33 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                        have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs35 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                        ·
                          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs37 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                            have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs40 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs42 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                      ·
                        have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs44 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                          have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs47 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
            ·
              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs49 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs51 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs53 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                    have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs55 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs57 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                        have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs60 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ)
      ·
        by_cases hs61 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)
        ·
          have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
          have hq2 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ) := by linarith
          have hq3 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs63 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
          ·
            by_cases hs64 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ)
            ·
              by_cases hs65 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by linarith
                have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs67 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs69 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs71 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
                    ·
                      by_cases hs72 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ)
                      ·
                        by_cases hs73 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs75 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                          ·
                            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                            have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs77 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                            ·
                              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs79 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                                have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs82 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                        ·
                          have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                          have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs84 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                          ·
                            by_cases hs85 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ)
                            ·
                              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs87 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                              ·
                                by_cases hs88 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                                  exact tetra8 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs92 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                            ·
                              by_cases hs93 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                                have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs97 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                        have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs99 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ)
                        ·
                          have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs101 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ)
                          ·
                            by_cases hs102 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                              have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs107 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
            ·
              by_cases hs108 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
                have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs110 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs112 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs114 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs116 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ)
                      ·
                        have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs118 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (-875 / 351 : ℝ) * m + (13145 / 2457 : ℝ) := by linarith
                          have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (1525 / 351 : ℝ) * m + (-1525 / 351 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-180 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (-13 / 7 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (50 / 27 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs122 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
        ·
          by_cases hs123 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ)
          ·
            have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by linarith
            have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs125 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
            ·
              by_cases hs126 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
                have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                have hq2 : 0 ≤ (-2620 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (20 / 7 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs129 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs131 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs133 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ)
                  ·
                    by_cases hs134 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ)
                    ·
                      have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                      have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-2620 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (20 / 7 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs138 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
          ·
            have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
            have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
            have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs140 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs142 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs144 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ)
                ·
                  by_cases hs145 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-960 / 91 : ℝ) * a + (100 / 13 : ℝ) * b + (875 / 351 : ℝ) * m + (8405 / 4914 : ℝ) := by linarith
                    have hq3 : 0 ≤ (100 / 13 : ℝ) * a + (-100 / 13 : ℝ) * b + (-1525 / 351 : ℝ) * m + (1403 / 702 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * a + (-400 / 61 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-200 / 61 : ℝ) * a + (200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (-23 / 27 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-2620 / 427 : ℝ) * a + (200 / 61 : ℝ) * b + (20 / 7 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs149 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ)
    ·
      by_cases hs150 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ)
      ·
        by_cases hs151 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ)
        ·
          have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
          have hq2 : 0 ≤ (90 / 91 : ℝ) * a + (-100 / 13 : ℝ) * b + (61 / 14 : ℝ) := by linarith
          have hq3 : 0 ≤ (-50 / 13 : ℝ) * a + (100 / 13 : ℝ) * b + (-50 / 27 : ℝ) * m + (-35 / 54 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs153 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs155 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
            ·
              by_cases hs156 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ)
              ·
                by_cases hs157 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
                  have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs159 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ)
                  ·
                    have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs162 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-100 / 27 : ℝ) * m + (100 / 27 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (1525 / 1296 : ℝ) * m + (-2929 / 1296 : ℝ) := by linarith
        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (875 / 1296 : ℝ) * m + (-13145 / 9072 : ℝ) := by linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs167 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ)
      ·
        by_cases hs168 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ)
        ·
          have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (305 / 168 : ℝ) * a + (25 / 12 : ℝ) * b + (-487 / 168 : ℝ) := by linarith
          have hq2 : 0 ≤ (25 / 24 : ℝ) * a + (-25 / 12 : ℝ) * b + (50 / 27 : ℝ) * m + (-175 / 216 : ℝ) := by linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs170 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
          ·
            have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ) := by linarith
            have hq2 : 0 ≤ (655 / 168 : ℝ) * a + (-25 / 12 : ℝ) * b + (-305 / 168 : ℝ) := by linarith
            have hq3 : 0 ≤ (-25 / 24 : ℝ) * a + (25 / 12 : ℝ) * b + (-50 / 27 : ℝ) * m + (175 / 216 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs173 : 0 ≤ (20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (-701 / 189 : ℝ)
        ·
          have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
          have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs175 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (-65 / 427 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (50 / 27 : ℝ) * m + (190 / 189 : ℝ) := by linarith
            have hq3 : 0 ≤ (-200 / 61 : ℝ) * b + (-50 / 27 : ℝ) * m + (5858 / 1647 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs177 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 61 : ℝ) * b + (-208 / 61 : ℝ) := by linarith
              have hq1 : 0 ≤ (-200 / 61 : ℝ) * b + (50 / 27 : ℝ) * m + (1405 / 1647 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-200 / 61 : ℝ) * b + (1948 / 427 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (-190 / 189 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (100 / 27 : ℝ) * m + (-46 / 27 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 12 : ℝ) * b + (-1525 / 1296 : ℝ) * m + (-1405 / 2592 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-50 / 27 : ℝ) * m + (701 / 189 : ℝ) := by linarith
              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-25 / 12 : ℝ) * b + (-875 / 1296 : ℝ) * m + (-8405 / 18144 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell20
