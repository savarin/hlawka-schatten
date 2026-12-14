module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell0
noncomputable def vertices : Fin 6 → Fin 3 → ℝ := ![![(19 / 50 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(19 / 50 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(7 / 10 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(7 / 10 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (19 / 50 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-75 / 8 : ℝ) * a + (105 / 16 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (-27 / 8 : ℝ))
    (hq2 : 0 ≤ (25 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-575 / 352 : ℝ))
    (hq3 : 0 ≤ (75 / 16 : ℝ) * a + (-50 / 11 : ℝ) * m + (-195 / 352 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (25 / 8 : ℝ) * a + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ), (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ), (-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (25 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (-73 / 32 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-75 / 8 : ℝ) * a + (105 / 16 : ℝ))
    (hq1 : 0 ≤ (75 / 16 : ℝ) * a + (50 / 11 : ℝ) * m + (-1763 / 352 : ℝ))
    (hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ))
    (hq3 : 0 ≤ (-25 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (575 / 352 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (75 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 32 : ℝ), (-25 / 16 : ℝ) * a + (35 / 32 : ℝ), (-25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ), (25 / 8 : ℝ) * a + (50 / 11 : ℝ) * m + (-689 / 176 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ))
    (hq3 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (689 / 176 : ℝ), (-25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ), (25 / 8 : ℝ) * a + (-75 / 16 : ℝ) * b + (19 / 32 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ))
    (hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (89 / 32 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ), (25 / 8 : ℝ) * a + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ), (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ), (25 / 16 : ℝ) * b + (-19 / 32 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * a + (-50 / 33 : ℝ) * m + (1459 / 528 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ), (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-50 / 33 : ℝ) * m + (19 / 33 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ), (25 / 8 : ℝ) * b + (-50 / 33 : ℝ) * m + (-323 / 528 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (-25 / 8 : ℝ) * a + (50 / 33 : ℝ) * m + (225 / 176 : ℝ), (-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 33 : ℝ) * m + (-10 / 11 : ℝ), (-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (25 / 8 : ℝ) * b + (50 / 33 : ℝ) * m + (-369 / 176 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ))
    (hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ))
    (hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ), (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (-25 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-19 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ))
    (hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (35 / 16 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (0 : ℝ), (25 / 8 : ℝ) * a + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ), (-25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (19 / 50 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-7 / 10 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (-27 / 8 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (25 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-575 / 352 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (75 / 16 : ℝ) * a + (-50 / 11 : ℝ) * m + (-195 / 352 : ℝ)
      ·
        have hq0 : 0 ≤ (-75 / 8 : ℝ) * a + (105 / 16 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 8 : ℝ) * a + (25 / 8 : ℝ) * b + (-27 / 8 : ℝ) := by linarith
        have hq2 : 0 ≤ (25 / 16 : ℝ) * a + (-25 / 8 : ℝ) * b + (50 / 11 : ℝ) * m + (-575 / 352 : ℝ) := by linarith
        have hq3 : 0 ≤ (75 / 16 : ℝ) * a + (-50 / 11 : ℝ) * m + (-195 / 352 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ)
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ)
                  ·
                    have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ)
                ·
                  by_cases hs19 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ)
                  ·
                    have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs24 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs27 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ)
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs29 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs32 : 0 ≤ (75 / 16 : ℝ) * a + (50 / 11 : ℝ) * m + (-1763 / 352 : ℝ)
      ·
        by_cases hs33 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (-75 / 8 : ℝ) * a + (105 / 16 : ℝ) := by linarith
          have hq1 : 0 ≤ (75 / 16 : ℝ) * a + (50 / 11 : ℝ) * m + (-1763 / 352 : ℝ) := by linarith
          have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (575 / 352 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs35 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ) := by linarith
            have hq3 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs37 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ)
            ·
              have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
              have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs39 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ)
              ·
                by_cases hs40 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs42 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ)
                  ·
                    by_cases hs43 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs45 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
                      ·
                        have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs49 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ)
                ·
                  by_cases hs50 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs52 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs56 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs58 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
            have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs60 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs62 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ)
              ·
                by_cases hs63 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ)
                ·
                  by_cases hs64 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs66 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs71 : 0 ≤ (75 / 16 : ℝ) * a + (50 / 11 : ℝ) * m + (-1763 / 352 : ℝ)
    ·
      by_cases hs72 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ)
      ·
        by_cases hs73 : 0 ≤ (-25 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (575 / 352 : ℝ)
        ·
          have hq0 : 0 ≤ (-75 / 8 : ℝ) * a + (105 / 16 : ℝ) := by linarith
          have hq1 : 0 ≤ (75 / 16 : ℝ) * a + (50 / 11 : ℝ) * m + (-1763 / 352 : ℝ) := by linarith
          have hq2 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 8 : ℝ) * b + (-35 / 16 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 16 : ℝ) * a + (25 / 8 : ℝ) * b + (-50 / 11 : ℝ) * m + (575 / 352 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs75 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ)
          ·
            by_cases hs76 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ)
            ·
              have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ) := by linarith
              have hq3 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs80 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ)
        ·
          by_cases hs81 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ) := by linarith
            have hq3 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs84 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs86 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ)
            ·
              have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
              have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs88 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs91 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ)
      ·
        by_cases hs92 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ)
        ·
          by_cases hs93 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 4 : ℝ) * b + (19 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-399 / 352 : ℝ) := by linarith
            have hq3 : 0 ≤ (-75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (1587 / 352 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs96 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs99 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ)
        ·
          by_cases hs100 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ)
          ·
            have hq0 : 0 ≤ (75 / 8 : ℝ) * b + (-57 / 16 : ℝ) := by linarith
            have hq1 : 0 ≤ (-75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (19 / 352 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (27 / 8 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (399 / 352 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs102 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ)
            ·
              have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
              have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs104 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ)
              ·
                by_cases hs105 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs109 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (-19 / 528 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (-100 / 33 : ℝ) * m + (1763 / 528 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs111 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ)
            ·
              by_cases hs112 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-529 / 176 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 8 : ℝ) * a + (100 / 33 : ℝ) * m + (65 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 8 : ℝ) * a + (-25 / 8 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs114 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs117 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ)
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-25 / 8 : ℝ) * a + (25 / 4 : ℝ) * b + (-19 / 16 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 16 : ℝ) * a + (-25 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-95 / 176 : ℝ) := by linarith
                have hq3 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (75 / 8 : ℝ) * a + (-75 / 8 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-75 / 16 : ℝ) * a + (75 / 16 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (25 / 8 : ℝ) * b + (35 / 16 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 16 : ℝ) * a + (25 / 16 : ℝ) * b + (-50 / 11 : ℝ) * m + (95 / 176 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell0
