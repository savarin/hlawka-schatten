module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12
noncomputable def vertices : Fin 6 → Fin 3 → ℝ := ![![(63 / 100 : ℝ), (63 / 100 : ℝ), (247 / 2500 : ℝ)], ![(63 / 100 : ℝ), (63 / 100 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (63 / 100 : ℝ), (1197 / 5000 : ℝ)], ![(1 : ℝ), (63 / 100 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (1 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (1 : ℝ), (23 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ))
    (hq2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ))
    (hq3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (100 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-25200 / 40811 : ℝ), (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (25200 / 40811 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (50 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-113 / 37 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ))
    (hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ))
    (hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ))
    (hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (150 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-50 / 37 : ℝ), (-50 / 37 : ℝ) * a + (50 / 37 : ℝ), (-1503 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (27 / 8 : ℝ), (1503 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1503 / 296 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ))
    (hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-12525 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (264889 / 133644 : ℝ), (-100 / 37 : ℝ) * a + (12525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (2603 / 3612 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (100 / 37 : ℝ) * a + (-150 / 37 : ℝ) * b + (63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ))
    (hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (263 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (180600 / 40811 : ℝ) * a + (1900 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-139789 / 40811 : ℝ), (-1900 / 1103 : ℝ) * a + (-180600 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (139789 / 40811 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ), (50 / 37 : ℝ) * b + (-63 / 74 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ))
    (hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (-100 / 37 : ℝ) * a + (5000 / 3309 : ℝ) * m + (245800 / 122433 : ℝ), (-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 3309 : ℝ) * m + (-2300 / 3309 : ℝ), (-5000 / 3309 : ℝ) * m + (2300 / 3309 : ℝ), (100 / 37 : ℝ) * b + (5000 / 3309 : ℝ) * m + (-293567 / 122433 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ))
    (hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ))
    (hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-150 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (100 / 37 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-2909 / 296 : ℝ) * a + (2909 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ), (2909 / 296 : ℝ) * a + (-57 / 8 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ))
    (hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ))
    (hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 903 : ℝ) * a + (-2425 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ), (-72725 / 33411 : ℝ) * a + (2425 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ), (-50 / 37 : ℝ) * a + (150 / 37 : ℝ) * b + (-63 / 37 : ℝ), (50 / 37 : ℝ) * a + (-50 / 37 : ℝ) * b + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ))
    (hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ))
    (hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ))
    (hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-260600 / 122433 : ℝ) * a + (1900 / 3309 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (260600 / 122433 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ), (401200 / 122433 : ℝ) * a + (-260600 / 122433 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (-1900 / 3309 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ), (1900 / 3309 : ℝ) * a + (401200 / 122433 : ℝ) * b + (-5000 / 3309 : ℝ) * m + (-278767 / 122433 : ℝ), (-1900 / 3309 : ℝ) * a + (-1900 / 3309 : ℝ) * b + (5000 / 3309 : ℝ) * m + (1900 / 3309 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (63 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ)
      ·
        have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by linarith
        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (-163 / 37 : ℝ) := by linarith
        have hq2 : 0 ≤ (50 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-29950 / 40811 : ℝ) := by linarith
        have hq3 : 0 ≤ (150 / 37 : ℝ) * a + (-5000 / 1103 : ℝ) * m + (-80350 / 40811 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
          have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
          ·
            have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
            have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by linarith
                  have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
                    have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
                  have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs20 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs23 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
                have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs25 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs28 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ)
      ·
        by_cases hs29 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by linarith
          have hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ) := by linarith
          have hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs31 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by linarith
            have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs33 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
              have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
              have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs35 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ)
              ·
                by_cases hs36 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
                  have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs38 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs41 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs44 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
        ·
          have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
          have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
          have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
          have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
          exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs46 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
            have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
            have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs48 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
            ·
              by_cases hs49 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ)
              ·
                have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs51 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ)
                ·
                  by_cases hs52 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                    have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs54 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                    ·
                      have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                      have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                      have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                  have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                  have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs58 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
              ·
                have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs60 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                  have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                  have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs63 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ)
    ·
      by_cases hs64 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ)
      ·
        by_cases hs65 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ)
        ·
          have hq0 : 0 ≤ (-300 / 37 : ℝ) * a + (300 / 37 : ℝ) := by linarith
          have hq1 : 0 ≤ (1903 / 296 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-1903 / 296 : ℝ) := by linarith
          have hq2 : 0 ≤ (200 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (-100 / 37 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1103 / 296 : ℝ) * a + (1103 / 148 : ℝ) * b + (-25 / 2 : ℝ) * m + (599 / 296 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs67 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ)
          ·
            by_cases hs68 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by linarith
              have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
              have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
        ·
          by_cases hs73 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by linarith
            have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
            have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs76 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs78 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
            ·
              by_cases hs79 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1103 : ℝ) * m + (4600 / 1103 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (10000 / 3309 : ℝ) * m + (160700 / 122433 : ℝ) := by linarith
                have hq3 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-4600 / 3309 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs81 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
              have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
              have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs85 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ)
      ·
        by_cases hs86 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ)
        ·
          have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-200 / 37 : ℝ) * b + (63 / 37 : ℝ) := by linarith
          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-2525 / 11137 : ℝ) * b + (2500 / 903 : ℝ) * m + (210089 / 133644 : ℝ) := by linarith
          have hq3 : 0 ≤ (-27575 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (378667 / 133644 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs88 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * b + (-189 / 37 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (163 / 37 : ℝ) := by linarith
            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (15150 / 40811 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-210089 / 81622 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
            have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
            have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
            have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs91 : 0 ≤ (-1900 / 1103 : ℝ) * a + (-235750 / 40811 : ℝ) * b + (5000 / 1103 : ℝ) * m + (349067 / 81622 : ℝ)
        ·
          have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
          have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
          have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
          have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs93 : 0 ≤ (100 / 37 : ℝ) * b + (10000 / 3309 : ℝ) * m + (-378667 / 122433 : ℝ)
          ·
            have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
            have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
            have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs95 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ)
            ·
              have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-3309 / 296 : ℝ) * a + (3309 / 296 : ℝ) * b + (-25 / 2 : ℝ) * m + (23 / 4 : ℝ) := by linarith
              have hq2 : 0 ≤ (2509 / 296 : ℝ) * a + (-1709 / 296 : ℝ) * b + (25 / 2 : ℝ) * m + (-1103 / 148 : ℝ) := by linarith
              have hq3 : 0 ≤ (-200 / 37 : ℝ) * a + (100 / 37 : ℝ) * b + (100 / 37 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs97 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
              ·
                have hq0 : 0 ≤ (300 / 37 : ℝ) * a + (-300 / 37 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-100 / 37 : ℝ) * a + (200 / 37 : ℝ) * b + (-63 / 37 : ℝ) := by linarith
                have hq2 : 0 ≤ (-117875 / 33411 : ℝ) * a + (47575 / 33411 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                have hq3 : 0 ≤ (-62725 / 33411 : ℝ) * a + (42725 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (55150 / 33411 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-3800 / 1103 : ℝ) * a + (-3800 / 1103 : ℝ) * b + (10000 / 1103 : ℝ) * m + (3800 / 1103 : ℝ) := by linarith
                have hq1 : 0 ≤ (3800 / 3309 : ℝ) * a + (471500 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-349067 / 122433 : ℝ) := by linarith
                have hq2 : 0 ≤ (471500 / 122433 : ℝ) * a + (-190300 / 122433 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (-3800 / 3309 : ℝ) := by linarith
                have hq3 : 0 ≤ (-190300 / 122433 : ℝ) * a + (3800 / 3309 : ℝ) * b + (-10000 / 3309 : ℝ) * m + (190300 / 122433 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell12
