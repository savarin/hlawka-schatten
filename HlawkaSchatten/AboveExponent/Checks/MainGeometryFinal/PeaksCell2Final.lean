module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(7 / 10 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(7 / 10 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (19 / 50 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ))
    (hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-50 / 11 : ℝ) * m + (197 / 44 : ℝ), (5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-593 / 528 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (-5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (9 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (63 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (-23 / 528 : ℝ), (-5 / 2 : ℝ) * a + (50 / 11 : ℝ) * m + (1 / 44 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-50 / 11 : ℝ) * m + (5 / 22 : ℝ), (-5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (155 / 528 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (-59 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ))
    (hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (-5 / 16 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (725 / 528 : ℝ), (5 / 2 : ℝ) * a + (50 / 11 : ℝ) * m + (-93 / 22 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 32 : ℝ) * b + (-50 / 11 : ℝ) * m + (2547 / 704 : ℝ), (-10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (50 / 11 : ℝ) * m + (653 / 2112 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (-277 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (811 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (-50 / 11 : ℝ) * m + (-1907 / 2112 : ℝ), (-75 / 32 : ℝ) * b + (50 / 11 : ℝ) * m + (-589 / 704 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (75 / 32 : ℝ) * b + (-50 / 11 : ℝ) * m + (765 / 704 : ℝ), (-10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (50 / 11 : ℝ) * m + (2435 / 2112 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (-763 / 192 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (325 / 192 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (-50 / 11 : ℝ) * m + (-125 / 2112 : ℝ), (75 / 32 : ℝ) * b + (50 / 11 : ℝ) * m + (-2371 / 704 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * b + (-75 / 22 : ℝ) * m + (613 / 176 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (25 / 22 : ℝ) * m + (377 / 528 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (10 / 3 : ℝ) * a + (-75 / 22 : ℝ) * m + (-137 / 132 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-75 / 22 : ℝ) * m + (611 / 132 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (25 / 22 : ℝ) * m + (-833 / 528 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ), (25 / 8 : ℝ) * b + (-75 / 22 : ℝ) * m + (19 / 176 : ℝ), (25 / 22 : ℝ) * m + (-19 / 44 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-25 / 8 : ℝ) * b + (75 / 22 : ℝ) * m + (25 / 176 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-25 / 22 : ℝ) * m + (965 / 528 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (10 / 3 : ℝ) * a + (75 / 22 : ℝ) * m + (-289 / 66 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-10 / 3 : ℝ) * a + (75 / 22 : ℝ) * m + (85 / 66 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-25 / 22 : ℝ) * m + (-245 / 528 : ℝ), (-25 / 22 : ℝ) * m + (15 / 22 : ℝ), (25 / 8 : ℝ) * b + (75 / 22 : ℝ) * m + (-569 / 176 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ)
      ·
        have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
        have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
        have hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
        have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ) := by linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
        have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs10 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
        ·
          by_cases hs11 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs13 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs15 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs17 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs19 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs25 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
    ·
      by_cases hs26 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
      ·
        by_cases hs27 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs29 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ)
              ·
                have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ) := by linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs39 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
      ·
        by_cases hs40 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
        ·
          have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs42 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ) := by linarith
            have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs45 : 0 ≤ (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
          have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs47 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs49 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell2
