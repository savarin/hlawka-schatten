module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4
noncomputable def vertices : Fin 6 → Fin 3 → ℝ := ![![(7 / 10 : ℝ), (7 / 10 : ℝ), (19 / 50 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (1 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (1 : ℝ), (3 / 5 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ))
    (hq2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-35 / 33 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 11 : ℝ) * m + (-25 / 11 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ), (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (50 / 11 : ℝ) * m + (-74 / 11 : ℝ))
    (hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ))
    (hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (35 / 33 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (5 : ℝ) * a + (-10 / 3 : ℝ) * b + (-5 / 3 : ℝ), (-5 / 3 : ℝ) * a + (5 / 3 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ), (10 / 3 : ℝ) * a + (50 / 11 : ℝ) * m + (-167 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (167 / 33 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (10 / 3 : ℝ) * a + (-5 : ℝ) * b + (7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (9 / 2 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ), (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ), (5 / 3 : ℝ) * b + (-7 / 6 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-50 / 33 : ℝ) * m + (43 / 11 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ), (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-50 / 33 : ℝ) * m + (19 / 33 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ), (10 / 3 : ℝ) * b + (-50 / 33 : ℝ) * m + (-58 / 33 : ℝ), (50 / 33 : ℝ) * m + (-19 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (-10 / 3 : ℝ) * a + (50 / 33 : ℝ) * m + (80 / 33 : ℝ), (-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (50 / 33 : ℝ) * m + (-10 / 11 : ℝ), (-50 / 33 : ℝ) * m + (10 / 11 : ℝ), (10 / 3 : ℝ) * b + (50 / 33 : ℝ) * m + (-107 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ))
    (hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ), (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (-5 / 3 : ℝ) * a + (5 : ℝ) * b + (-7 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ))
    (hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ))
    (hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (5 / 3 : ℝ) * b + (10 / 3 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (0 : ℝ), (10 / 3 : ℝ) * a + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ), (-10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (7 / 10 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (7 / 10 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-1 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (19 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-3 / 5 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-35 / 33 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (5 : ℝ) * a + (-50 / 11 : ℝ) * m + (-25 / 11 : ℝ)
      ·
        have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by linarith
        have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-17 / 3 : ℝ) := by linarith
        have hq2 : 0 ≤ (5 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-35 / 33 : ℝ) := by linarith
        have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 11 : ℝ) * m + (-25 / 11 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs9 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ)
            ·
              by_cases hs10 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs18 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ)
                ·
                  by_cases hs19 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs24 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs27 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs29 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs32 : 0 ≤ (5 : ℝ) * a + (50 / 11 : ℝ) * m + (-74 / 11 : ℝ)
      ·
        by_cases hs33 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 11 : ℝ) * m + (-74 / 11 : ℝ) := by linarith
          have hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ) := by linarith
          have hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (35 / 33 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs35 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ) := by linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs37 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs39 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ)
              ·
                by_cases hs40 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs42 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ)
                  ·
                    by_cases hs43 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs45 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs49 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ)
                ·
                  by_cases hs50 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs52 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs56 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
        ·
          have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs58 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs60 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs62 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ)
              ·
                by_cases hs63 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ)
                ·
                  by_cases hs64 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs66 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs71 : 0 ≤ (5 : ℝ) * a + (50 / 11 : ℝ) * m + (-74 / 11 : ℝ)
    ·
      by_cases hs72 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ)
      ·
        by_cases hs73 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (35 / 33 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (10 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 11 : ℝ) * m + (-74 / 11 : ℝ) := by linarith
          have hq2 : 0 ≤ (20 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-10 / 3 : ℝ) := by linarith
          have hq3 : 0 ≤ (-5 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (35 / 33 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs75 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ)
          ·
            by_cases hs76 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs80 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
        ·
          by_cases hs81 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ) := by linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs84 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs86 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs88 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs91 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ)
      ·
        by_cases hs92 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ)
        ·
          by_cases hs93 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-20 / 3 : ℝ) * b + (7 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (-37 / 66 : ℝ) := by linarith
            have hq3 : 0 ≤ (-5 : ℝ) * b + (-50 / 11 : ℝ) * m + (137 / 22 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
            exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs96 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs99 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ)
        ·
          by_cases hs100 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * b + (-7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-5 : ℝ) * b + (50 / 11 : ℝ) * m + (39 / 22 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (17 / 3 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (37 / 66 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs102 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ)
            ·
              have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs104 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ)
              ·
                by_cases hs105 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs109 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 11 : ℝ) * m + (-38 / 11 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (-13 / 11 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-100 / 33 : ℝ) * m + (148 / 33 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (-100 / 33 : ℝ) * m + (38 / 33 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs111 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ)
            ·
              by_cases hs112 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ)
              ·
                have hq0 : 0 ≤ (-100 / 11 : ℝ) * m + (60 / 11 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-137 / 33 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (100 / 33 : ℝ) * m + (50 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-10 / 3 : ℝ) * b + (100 / 33 : ℝ) * m + (-20 / 11 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs114 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs117 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ)
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (20 / 3 : ℝ) * b + (-7 / 3 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 3 : ℝ) * a + (-5 / 3 : ℝ) * b + (50 / 11 : ℝ) * m + (20 / 33 : ℝ) := by linarith
                have hq3 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (-50 / 11 : ℝ) * m + (30 / 11 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (-5 : ℝ) * a + (5 : ℝ) * b + (50 / 11 : ℝ) * m + (-19 / 11 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 3 : ℝ) * a + (10 / 3 : ℝ) * b + (10 / 3 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 3 : ℝ) * a + (5 / 3 : ℝ) * b + (-50 / 11 : ℝ) * m + (-20 / 33 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell4
