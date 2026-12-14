module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(7 / 10 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(7 / 10 : ℝ), (19 / 50 : ℝ), (1 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)], ![(7 / 10 : ℝ), (7 / 10 : ℝ), (1 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (1 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (3 / 5 : ℝ)], ![(1 : ℝ), (7 / 10 : ℝ), (1 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * m + (17 / 4 : ℝ), (5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-43 / 48 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (-5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (9 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ))
    (hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (63 / 16 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (-13 / 48 : ℝ), (-5 / 2 : ℝ) * a + (5 / 2 : ℝ) * m + (1 / 4 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ), (5 / 6 : ℝ) * a + (-7 / 12 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-5 / 2 : ℝ) * m + (0 : ℝ), (-5 / 6 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (25 / 48 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (25 / 8 : ℝ) * b + (-59 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ))
    (hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (5 / 2 : ℝ) * a + (-25 / 8 : ℝ) * b + (-5 / 16 : ℝ), (-5 / 6 : ℝ) * a + (5 / 6 : ℝ), (-5 / 6 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (55 / 48 : ℝ), (5 / 2 : ℝ) * a + (5 / 2 : ℝ) * m + (-4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (217 / 64 : ℝ), (-10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (103 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (-277 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ))
    (hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-75 / 32 : ℝ) * b + (811 / 192 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (10 / 3 : ℝ) * a + (25 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (-217 / 192 : ℝ), (-75 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (-39 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ), (25 / 32 : ℝ) * b + (-19 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (75 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (55 / 64 : ℝ), (-10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (265 / 192 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (-763 / 192 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-10 / 3 : ℝ) * a + (75 / 32 : ℝ) * b + (325 / 192 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (-25 / 32 : ℝ) * b + (35 / 64 : ℝ), (10 / 3 : ℝ) * a + (-25 / 32 : ℝ) * b + (-5 / 2 : ℝ) * m + (-55 / 192 : ℝ), (75 / 32 : ℝ) * b + (5 / 2 : ℝ) * m + (-201 / 64 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 8 : ℝ) * b + (-15 / 8 : ℝ) * m + (53 / 16 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (5 / 8 : ℝ) * m + (37 / 48 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (10 / 3 : ℝ) * a + (-15 / 8 : ℝ) * m + (-29 / 24 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 3 : ℝ) * a + (-15 / 8 : ℝ) * m + (107 / 24 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (5 / 8 : ℝ) * m + (-73 / 48 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ), (25 / 8 : ℝ) * b + (-15 / 8 : ℝ) * m + (-1 / 16 : ℝ), (5 / 8 : ℝ) * m + (-3 / 8 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ))
    (hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ))
    (hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-25 / 8 : ℝ) * b + (15 / 8 : ℝ) * m + (5 / 16 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-5 / 8 : ℝ) * m + (85 / 48 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (10 / 3 : ℝ) * a + (15 / 8 : ℝ) * m + (-101 / 24 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ))
    (hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ))
    (hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-10 / 3 : ℝ) * a + (15 / 8 : ℝ) * m + (35 / 24 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-5 / 8 : ℝ) * m + (-25 / 48 : ℝ), (-5 / 8 : ℝ) * m + (5 / 8 : ℝ), (25 / 8 : ℝ) * b + (15 / 8 : ℝ) * m + (-49 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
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
    (h4 : (3 / 5 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ)
      ·
        have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
        have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
        have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
        have hq3 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by linarith
        have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
        have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
        exact tetra10 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs10 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
        ·
          by_cases hs11 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs13 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs15 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ)
              ·
                have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
                have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs17 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs19 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs21 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 4 : ℝ) * b + (35 / 8 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (55 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs25 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
    ·
      by_cases hs26 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ)
      ·
        by_cases hs27 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (20 / 3 : ℝ) * a + (-14 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs29 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
          ·
            have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ)
              ·
                have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
                have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by linarith
                have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ)
                ·
                  have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
              have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-5 : ℝ) * m + (5 : ℝ) := by linarith
        have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-59 / 16 : ℝ) := by linarith
        have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
        exact tetra11 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs39 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ)
      ·
        by_cases hs40 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
        ·
          have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (25 / 8 : ℝ) * b + (-217 / 48 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs42 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
          ·
            have hq0 : 0 ≤ (-20 / 3 : ℝ) * a + (20 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ) := by linarith
            have hq2 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs45 : 0 ≤ (10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (-29 / 6 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
          have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
          have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs47 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
            have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (5 / 2 : ℝ) * m + (5 / 6 : ℝ) := by linarith
            have hq3 : 0 ≤ (-25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (59 / 16 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs49 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 4 : ℝ) * b + (-19 / 8 : ℝ) := by linarith
              have hq1 : 0 ≤ (-25 / 8 : ℝ) * b + (5 / 2 : ℝ) * m + (-5 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (217 / 48 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (-5 / 6 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5 : ℝ) * m + (-3 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 8 : ℝ) * b + (-5 / 2 : ℝ) * m + (5 / 16 : ℝ) := by linarith
              have hq2 : 0 ≤ (-10 / 3 : ℝ) * a + (-5 / 2 : ℝ) * m + (29 / 6 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-25 / 8 : ℝ) * b + (-55 / 48 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell3
