module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell2
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 2500 : ℝ)], ![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (133 / 1250 : ℝ)], ![(16 / 25 : ℝ), (16 / 25 : ℝ), (19 / 50 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (209 / 2500 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(21 / 25 : ℝ), (16 / 25 : ℝ), (114 / 625 : ℝ)], ![(21 / 25 : ℝ), (16 / 25 : ℝ), (19 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq2 : 0 ≤ (-115 / 98 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 931 : ℝ) * m + (6982 / 3185 : ℝ))
    (hq3 : 0 ≤ (-375 / 98 : ℝ) * a + (-2500 / 931 : ℝ) * m + (170 / 49 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-505 / 196 : ℝ) * a + (-2500 / 931 : ℝ) * m + (654 / 245 : ℝ), (15 / 196 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 931 : ℝ) * m + (4434 / 3185 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-15 / 4 : ℝ) * a + (50 / 13 : ℝ) * b + (61 / 65 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-475 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (85 / 18 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    (hq3 : 0 ≤ (115 / 72 : ℝ) * a + (1225 / 234 : ℝ) * b + (-625 / 171 : ℝ) * m + (-3491 / 1170 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-15 / 4 : ℝ) * a + (-50 / 13 : ℝ) * b + (316 / 65 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (205 / 72 : ℝ) * a + (1225 / 234 : ℝ) * b + (-625 / 171 : ℝ) * m + (-4427 / 1170 : ℝ), (-385 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (353 / 90 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq2 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ))
    (hq3 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (185 / 52 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-1331 / 780 : ℝ), (-55 / 52 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (1613 / 780 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (15 / 4 : ℝ) * a + (50 / 13 : ℝ) * b + (-1199 / 260 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ))
    (hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    (hq3 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (15 / 4 : ℝ) * a + (-50 / 13 : ℝ) * b + (-179 / 260 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-20 / 13 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-31 / 65 : ℝ), (105 / 26 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-401 / 130 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ))
    (hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2525 / 1274 : ℝ) * b + (-2500 / 931 : ℝ) * m + (4519 / 2548 : ℝ), (-5 : ℝ) * a + (75 / 1274 : ℝ) * b + (2500 / 931 : ℝ) * m + (40223 / 12740 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (5 : ℝ) * a + (-75 / 26 : ℝ) * b + (-547 / 260 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ))
    (hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    (hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-75 / 26 : ℝ) * b + (1377 / 260 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (245 / 39 : ℝ) * a + (2125 / 1014 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-48583 / 10140 : ℝ), (-50 / 39 : ℝ) * a + (-4075 / 1014 : ℝ) * b + (2500 / 741 : ℝ) * m + (4709 / 2028 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ), (25 / 26 : ℝ) * b + (-19 / 52 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ))
    (hq3 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (475 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-131 / 234 : ℝ), (-5 : ℝ) * a + (-175 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (4129 / 1170 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (5 : ℝ) * a + (75 / 26 : ℝ) * b + (-328 / 65 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ))
    (hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (1225 / 338 : ℝ) * b + (1250 / 247 : ℝ) * m + (-275 / 169 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq3 : 0 ≤ (90 / 13 : ℝ) * a + (75 / 338 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-3409 / 845 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-5 : ℝ) * a + (75 / 26 : ℝ) * b + (153 / 65 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (-25 / 26 : ℝ) * b + (8 / 13 : ℝ), (90 / 13 : ℝ) * a + (-125 / 169 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-2889 / 845 : ℝ), (-25 / 13 : ℝ) * a + (450 / 169 : ℝ) * b + (1250 / 247 : ℝ) * m + (-171 / 169 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ))
    (hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-50 / 13 : ℝ) * b + (50 / 19 : ℝ) * m + (19 / 13 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 57 : ℝ) * m + (404 / 195 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (5 : ℝ) * a + (50 / 19 : ℝ) * m + (-21 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (-109 / 39 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 57 : ℝ) * m + (43 / 15 : ℝ))
    (hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-5 : ℝ) * a + (50 / 19 : ℝ) * m + (16 / 5 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-50 / 57 : ℝ) * m + (-274 / 195 : ℝ), (-50 / 57 : ℝ) * m + (1 / 3 : ℝ), (50 / 13 : ℝ) * b + (50 / 19 : ℝ) * m + (-32 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ))
    (hq1 : 0 ≤ (-11 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (43 / 15 : ℝ))
    (hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ))
    (hq3 : 0 ≤ (4 / 3 : ℝ) * a + (-98 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (44 / 39 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-4 : ℝ) * a + (1 : ℝ) * b + (-50 / 19 : ℝ) * m + (16 / 5 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (1 : ℝ) * a + (-37 / 13 : ℝ) * b + (-50 / 19 : ℝ) * m + (19 / 13 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (14 / 3 : ℝ) * a + (137 / 39 : ℝ) * b + (50 / 57 : ℝ) * m + (-1039 / 195 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ))
    (hq1 : 0 ≤ (4 / 3 : ℝ) * a + (202 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (-109 / 39 : ℝ))
    (hq2 : 0 ≤ (19 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (-68 / 15 : ℝ))
    (hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-16 / 3 : ℝ) * a + (-163 / 39 : ℝ) * b + (50 / 57 : ℝ) * m + (1169 / 195 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (1 : ℝ) * a + (63 / 13 : ℝ) * b + (-50 / 19 : ℝ) * m + (-32 / 13 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (6 : ℝ) * a + (1 : ℝ) * b + (-50 / 19 : ℝ) * m + (-21 / 5 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ), (-1 / 3 : ℝ) * a + (-1 / 3 : ℝ) * b + (50 / 57 : ℝ) * m + (1 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (19 / 50 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-115 / 98 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 931 : ℝ) * m + (6982 / 3185 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-375 / 98 : ℝ) * a + (-2500 / 931 : ℝ) * m + (170 / 49 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
        have hq2 : 0 ≤ (-115 / 98 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 931 : ℝ) * m + (6982 / 3185 : ℝ) := by linarith
        have hq3 : 0 ≤ (-375 / 98 : ℝ) * a + (-2500 / 931 : ℝ) * m + (170 / 49 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
        have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
        exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-475 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (85 / 18 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (85 / 18 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (115 / 72 : ℝ) * a + (1225 / 234 : ℝ) * b + (-625 / 171 : ℝ) * m + (-3491 / 1170 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ)
          ·
            have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs11 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ)
            ·
              by_cases hs12 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs14 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs16 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs18 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ) := by linarith
                      have hq3 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs21 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs23 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs25 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ) := by linarith
                    have hq3 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs28 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
        ·
          by_cases hs29 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ)
          ·
            have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
            exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs31 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ)
            ·
              by_cases hs32 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs34 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
                ·
                  have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (1225 / 338 : ℝ) * b + (1250 / 247 : ℝ) * m + (-275 / 169 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (75 / 338 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-3409 / 845 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                    have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ)
                    ·
                      by_cases hs39 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ) := by linarith
                        have hq3 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (1225 / 338 : ℝ) * b + (1250 / 247 : ℝ) * m + (-275 / 169 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (75 / 338 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-3409 / 845 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                have hq1 : 0 ≤ (-11 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 / 3 : ℝ) * a + (-98 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ)
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-25 / 156 : ℝ) * b + (625 / 171 : ℝ) * m + (3409 / 1170 : ℝ) := by linarith
                    have hq3 : 0 ≤ (625 / 156 : ℝ) * b + (-625 / 171 : ℝ) * m + (-275 / 234 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-25 / 13 : ℝ) * a + (1225 / 338 : ℝ) * b + (1250 / 247 : ℝ) * m + (-275 / 169 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-100 / 13 : ℝ) * b + (64 / 13 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (1225 / 338 : ℝ) * b + (1250 / 247 : ℝ) * m + (-275 / 169 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (50 / 13 : ℝ) * b + (113 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (90 / 13 : ℝ) * a + (75 / 338 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-3409 / 845 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-11 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
                      have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 / 3 : ℝ) * a + (-98 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 / 3 : ℝ) * a + (202 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
          have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
          have hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs53 : 0 ≤ (-475 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (85 / 18 : ℝ)
    ·
      by_cases hs54 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (115 / 72 : ℝ) * a + (1225 / 234 : ℝ) * b + (-625 / 171 : ℝ) * m + (-3491 / 1170 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-475 / 72 : ℝ) * a + (-25 / 18 : ℝ) * b + (625 / 171 : ℝ) * m + (85 / 18 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (115 / 72 : ℝ) * a + (1225 / 234 : ℝ) * b + (-625 / 171 : ℝ) * m + (-3491 / 1170 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ)
            ·
              have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
              have hq2 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ) := by linarith
              have hq3 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
              exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ) := by linarith
                have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ)
                  ·
                    have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs69 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ)
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs72 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ)
        ·
          have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
          have hq2 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ) := by linarith
          have hq3 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
          have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
          have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs75 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ)
      ·
        by_cases hs76 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ)
        ·
          by_cases hs77 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (5 / 26 : ℝ) * a + (-50 / 13 : ℝ) * b + (2500 / 741 : ℝ) * m + (397 / 390 : ℝ) := by linarith
            have hq3 : 0 ≤ (125 / 26 : ℝ) * a + (-2500 / 741 : ℝ) * m + (-215 / 78 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * b + (200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs80 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ) := by linarith
            have hq2 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (-15 / 52 : ℝ) * a + (75 / 13 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-397 / 260 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
            have hq1 : 0 ≤ (-11 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (43 / 15 : ℝ) := by linarith
            have hq2 : 0 ≤ (5 : ℝ) * a + (50 / 13 : ℝ) * b + (-368 / 65 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 / 3 : ℝ) * a + (-98 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (44 / 39 : ℝ) := by linarith
            exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs83 : 0 ≤ (275 / 52 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-215 / 52 : ℝ)
        ·
          have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
          have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
          have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
          exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ)
          ·
            have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 : ℝ) * a + (-50 / 13 : ℝ) * b + (-113 / 65 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-575 / 637 : ℝ) * b + (2500 / 931 : ℝ) * m + (22439 / 6370 : ℝ) := by linarith
            have hq3 : 0 ≤ (-1875 / 637 : ℝ) * b + (-2500 / 931 : ℝ) * m + (2725 / 1274 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs87 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ)
            ·
              have hq0 : 0 ≤ (100 / 13 : ℝ) * b + (-38 / 13 : ℝ) := by linarith
              have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (-2525 / 507 : ℝ) * b + (2500 / 741 : ℝ) * m + (2725 / 1014 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
              have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (575 / 507 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-22439 / 5070 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-8 / 3 : ℝ) * a + (-8 / 3 : ℝ) * b + (400 / 57 : ℝ) * m + (8 / 3 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 / 3 : ℝ) * a + (202 / 39 : ℝ) * b + (-200 / 57 : ℝ) * m + (-109 / 39 : ℝ) := by linarith
              have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (4 / 3 : ℝ) * b + (-200 / 57 : ℝ) * m + (-68 / 15 : ℝ) := by linarith
              have hq3 : 0 ≤ (-5 : ℝ) * a + (-50 / 13 : ℝ) * b + (368 / 65 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell2
