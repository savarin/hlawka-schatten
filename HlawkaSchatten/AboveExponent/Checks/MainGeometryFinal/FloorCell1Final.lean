module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(16 / 25 : ℝ), (9 / 50 : ℝ), (9 / 50 : ℝ)], ![(16 / 25 : ℝ), (9 / 25 : ℝ), (0 : ℝ)], ![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 2500 : ℝ)], ![(16 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(21 / 25 : ℝ), (2 / 25 : ℝ), (2 / 25 : ℝ)], ![(21 / 25 : ℝ), (4 / 25 : ℝ), (0 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (209 / 2500 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ))
    (hq2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ))
    (hq3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1333 / 450 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (42703 / 11250 : ℝ), (-259 / 90 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2072 / 1125 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-41 / 100 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (-797 / 1250 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ))
    (hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ))
    (hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (-45 : ℝ) * a + (-50 : ℝ) * b + (239 / 5 : ℝ), (156295 / 3724 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-210536 / 4655 : ℝ), (-5995 / 1862 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (11302 / 4655 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ), (5 / 4 : ℝ) * a + (-4 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ))
    (hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ))
    (hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-1991 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (163433 / 30000 : ℝ), (643 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-13503 / 2000 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (319 / 100 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-22097 / 7500 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ))
    (hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ))
    (hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (-5 / 4 : ℝ) * a + (21 / 20 : ℝ), (65 / 22 : ℝ) * a + (-50 / 11 : ℝ) * b + (-83 / 110 : ℝ), (16235 / 10868 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-356561 / 163020 : ℝ), (445 / 247 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-4847 / 3705 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ))
    (hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (194550 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2041 / 1813 : ℝ), (-5 : ℝ) * a + (-101450 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (38968 / 9065 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (5 : ℝ) * a + (150 / 37 : ℝ) * b + (-877 / 185 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ))
    (hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ))
    (hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-5 : ℝ) * a + (150 / 37 : ℝ) * b + (492 / 185 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (-50 / 37 : ℝ) * b + (19 / 37 : ℝ), (245 / 39 : ℝ) * a + (5950 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-30608 / 7215 : ℝ), (-50 / 39 : ℝ) * a + (18750 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (22 / 1443 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ))
    (hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10805 / 1486 : ℝ) * b + (3375 / 1486 : ℝ) * m + (19 / 10 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (-5 : ℝ) * a + (8305 / 1486 : ℝ) * b + (-875 / 1486 : ℝ) * m + (23 / 10 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (5 : ℝ) * a + (-1875 / 743 : ℝ) * b + (1875 / 743 : ℝ) * m + (-16 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ))
    (hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 : ℝ) * a + (-1875 / 743 : ℝ) * b + (1875 / 743 : ℝ) * m + (21 / 5 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (10 / 3 : ℝ) * a + (-5180 / 2229 : ℝ) * b + (-750 / 743 : ℝ) * m + (-23 / 15 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (625 / 743 : ℝ) * b + (-625 / 743 : ℝ) * m + (0 : ℝ), (5 / 3 : ℝ) * a + (1430 / 2229 : ℝ) * b + (2000 / 743 : ℝ) * m + (-5 / 3 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ))
    (hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ))
    (hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ))
    (hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-6035 / 832 : ℝ) * a + (-1875 / 832 : ℝ) * b + (-1875 / 832 : ℝ) * m + (26847 / 4160 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (27715 / 3328 : ℝ) * a + (-9725 / 3328 : ℝ) * b + (31875 / 3328 : ℝ) * m + (-108623 / 16640 : ℝ), (-16075 / 3328 : ℝ) * a + (4725 / 3328 : ℝ) * b + (-36875 / 3328 : ℝ) * m + (16075 / 3328 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ))
    (hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ))
    (hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ))
    (hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2425 / 624 : ℝ) * a + (-2425 / 624 : ℝ) * b + (3125 / 1872 : ℝ) * m + (2425 / 624 : ℝ), (-3265 / 1248 : ℝ) * a + (2975 / 1248 : ℝ) * b + (-11875 / 3744 : ℝ) * m + (11333 / 6240 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (2285 / 832 : ℝ) * a + (-1875 / 832 : ℝ) * b + (-1875 / 832 : ℝ) * m + (-3937 / 4160 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ), (625 / 832 : ℝ) * a + (625 / 832 : ℝ) * b + (625 / 832 : ℝ) * m + (-625 / 832 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ))
    (hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ))
    (hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ))
    (hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (-9995 / 2569 : ℝ) * a + (2850 / 2569 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (39699 / 12845 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (33745 / 28259 : ℝ) * a + (-107550 / 28259 : ℝ) * b + (-5000 / 2569 : ℝ) * m + (85606 / 141295 : ℝ), (50 / 11 : ℝ) * a + (50 / 11 : ℝ) * b + (-50 / 11 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ))
    (hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ))
    (hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ))
    (hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (34200 / 2569 : ℝ) * a + (-94250 / 2569 : ℝ) * b + (-90000 / 2569 : ℝ) * m + (14611 / 2569 : ℝ), (-45145 / 2569 : ℝ) * a + (96150 / 2569 : ℝ) * b + (85000 / 2569 : ℝ) * m + (-28606 / 12845 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ), (15695 / 2569 : ℝ) * a + (2850 / 2569 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (-55354 / 12845 : ℝ), (-950 / 2569 : ℝ) * a + (-950 / 2569 : ℝ) * b + (2500 / 2569 : ℝ) * m + (950 / 2569 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ)
      ·
        have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-83 / 50 : ℝ) * a + (5 / 2 : ℝ) * b + (5 / 2 : ℝ) * m + (203 / 1250 : ℝ) := by linarith
        have hq2 : 0 ≤ (-3791 / 900 : ℝ) * a + (-95 / 18 : ℝ) * b + (5 / 18 : ℝ) * m + (51703 / 11250 : ℝ) := by linarith
        have hq3 : 0 ≤ (-743 / 180 : ℝ) * a + (25 / 9 : ℝ) * b + (-25 / 9 : ℝ) * m + (2972 / 1125 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ)
          ·
            have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ) := by linarith
            have hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
            ·
              by_cases hs9 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
                have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
                have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs11 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
                ·
                  by_cases hs12 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                    have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                    have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs14 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                    ·
                      by_cases hs15 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                        have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                        exact tetra4 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs17 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs19 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs22 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                      ·
                        by_cases hs23 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs25 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs30 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
              ·
                by_cases hs31 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
                ·
                  by_cases hs32 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                    have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                    have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs34 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                      have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs36 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                      ·
                        by_cases hs37 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs39 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs42 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                          have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs46 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                  have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs48 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                    have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs50 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs53 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
            have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs55 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
            ·
              by_cases hs56 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs58 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
                ·
                  by_cases hs59 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                    have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs61 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs63 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
              have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs68 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ)
      ·
        by_cases hs69 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ) := by linarith
          have hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ) := by linarith
          have hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs71 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
          ·
            by_cases hs72 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ)
            ·
              by_cases hs73 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
                have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
                have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs75 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
                ·
                  by_cases hs76 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                    have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                    have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs78 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
                    ·
                      by_cases hs79 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                        have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                        exact tetra4 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs81 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs83 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs87 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                    have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs90 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
              ·
                by_cases hs91 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                  have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                  have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs93 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                    have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                    have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs96 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                  have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs99 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
              have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs101 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs104 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
        ·
          by_cases hs105 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ)
          ·
            by_cases hs106 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
            ·
              have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
              have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
              have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs109 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
            ·
              by_cases hs110 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
              have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs114 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
            have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
            have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs116 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
            ·
              by_cases hs117 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs119 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                  have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                  have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
              have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
              have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
              have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs123 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ)
    ·
      by_cases hs124 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ)
      ·
        by_cases hs125 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ)
        ·
          have hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-16645 / 3724 : ℝ) * a + (-50 / 49 : ℝ) * b + (2500 / 931 : ℝ) * m + (15026 / 4655 : ℝ) := by linarith
          have hq2 : 0 ≤ (-185 / 4 : ℝ) * a + (-50 : ℝ) * b + (243 / 5 : ℝ) := by linarith
          have hq3 : 0 ≤ (37910 / 931 : ℝ) * a + (2500 / 49 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-206812 / 4655 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs127 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
          ·
            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs129 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
            ·
              by_cases hs130 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
              ·
                have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
                have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
                have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs132 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                  have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs134 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                    have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs136 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs138 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                        have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs141 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs143 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs145 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ)
                  ·
                    by_cases hs146 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs148 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs150 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ)
                        ·
                          have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                          have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                          have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                    have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
        exact tetra7 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs155 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ)
      ·
        by_cases hs156 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ)
        ·
          by_cases hs157 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (111 / 25 : ℝ) * a + (5 / 3 : ℝ) * b + (5 / 3 : ℝ) * m + (-7493 / 1875 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1491 / 400 : ℝ) * a + (-95 / 12 : ℝ) * b + (55 / 12 : ℝ) * m + (131933 / 30000 : ℝ) := by linarith
            have hq3 : 0 ≤ (743 / 80 : ℝ) * a + (25 / 4 : ℝ) * b + (-25 / 4 : ℝ) * m + (-15603 / 2000 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
            have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs160 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
          ·
            by_cases hs161 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ)
            ·
              have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
              have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
              have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
              have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs164 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
            ·
              by_cases hs165 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
                have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs167 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
                ·
                  have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                  have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs169 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ)
                  ·
                    by_cases hs170 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs172 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                        have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs174 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                          have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                          have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs176 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                          ·
                            have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                            have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs178 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                              have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                              have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                              have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                              have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs181 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs183 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ)
                      ·
                        by_cases hs184 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ)
                        ·
                          have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                          have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs186 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                          ·
                            have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                            have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs188 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                              have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                              have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                              have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                              have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs191 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                        ·
                          have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                          have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs193 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                            have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                            have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                            have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                            have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
              have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
              have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
              have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs197 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ)
        ·
          by_cases hs198 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ)
          ·
            have hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (3015 / 988 : ℝ) * a + (-50 / 39 : ℝ) * b + (2500 / 741 : ℝ) * m + (-34949 / 14820 : ℝ) := by linarith
            have hq2 : 0 ≤ (185 / 44 : ℝ) * a + (-50 / 11 : ℝ) * b + (-397 / 220 : ℝ) := by linarith
            have hq3 : 0 ≤ (7455 / 2717 : ℝ) * a + (2500 / 429 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-131933 / 40755 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs200 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
              have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs202 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs204 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs206 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                    have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs209 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ)
          ·
            by_cases hs210 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ)
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 : ℝ) * a + (200 / 37 : ℝ) * b + (-972 / 185 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (-54900 / 34447 : ℝ) * b + (2500 / 931 : ℝ) * m + (34313 / 9065 : ℝ) := by linarith
              have hq3 : 0 ≤ (241100 / 34447 : ℝ) * b + (-2500 / 931 : ℝ) * m + (-2972 / 1813 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs212 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
              ·
                have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
                have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
                have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs214 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ)
                ·
                  have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                  have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                  have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs216 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs218 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                      have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs220 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                        have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs222 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                          have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                          have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                          have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                          have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs225 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ)
            ·
              have hq0 : 0 ≤ (-400 / 37 : ℝ) * b + (152 / 37 : ℝ) := by linarith
              have hq1 : 0 ≤ (-50 / 39 : ℝ) * a + (31100 / 9139 : ℝ) * b + (2500 / 741 : ℝ) * m + (-719 / 1443 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 : ℝ) * a + (200 / 37 : ℝ) * b + (397 / 185 : ℝ) := by linarith
              have hq3 : 0 ≤ (245 / 39 : ℝ) * a + (18300 / 9139 : ℝ) * b + (-2500 / 741 : ℝ) * m + (-34313 / 7215 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs227 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ)
              ·
                by_cases hs228 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (-16 / 5 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (7055 / 1486 : ℝ) * b + (375 / 1486 : ℝ) * m + (23 / 10 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-12055 / 1486 : ℝ) * b + (4625 / 1486 : ℝ) * m + (19 / 10 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs230 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs232 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                      have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs234 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                      ·
                        have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                        have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                        have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                        have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs237 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 743 : ℝ) * b + (-5000 / 743 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 3 : ℝ) * a + (-445 / 2229 : ℝ) * b + (2625 / 743 : ℝ) * m + (-5 / 3 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 : ℝ) * a + (-2500 / 743 : ℝ) * b + (2500 / 743 : ℝ) * m + (21 / 5 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10 / 3 : ℝ) * a + (-7055 / 2229 : ℝ) * b + (-125 / 743 : ℝ) * m + (-23 / 15 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs239 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ)
                  ·
                    have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1665 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (7493 / 1040 : ℝ) := by linarith
                    have hq2 : 0 ≤ (25215 / 3328 : ℝ) * a + (-12225 / 3328 : ℝ) * b + (29375 / 3328 : ℝ) * m + (-96123 / 16640 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-18575 / 3328 : ℝ) * a + (2225 / 3328 : ℝ) * b + (-39375 / 3328 : ℝ) * m + (18575 / 3328 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs241 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ)
                    ·
                      have hq0 : 0 ≤ (625 / 104 : ℝ) * a + (625 / 104 : ℝ) * b + (625 / 104 : ℝ) * m + (-625 / 104 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-11575 / 2496 : ℝ) * a + (-11575 / 2496 : ℝ) * b + (6875 / 7488 : ℝ) * m + (11575 / 2496 : ℝ) := by linarith
                      have hq2 : 0 ≤ (415 / 208 : ℝ) * a + (-625 / 208 : ℝ) * b + (-625 / 208 : ℝ) * m + (-203 / 1040 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-8405 / 2496 : ℝ) * a + (4075 / 2496 : ℝ) * b + (-29375 / 7488 : ℝ) * m + (32041 / 12480 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs243 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                        have hq1 : 0 ≤ (138900 / 28259 : ℝ) * a + (138900 / 28259 : ℝ) * b + (-2500 / 2569 : ℝ) * m + (-138900 / 28259 : ℝ) := by linarith
                        have hq2 : 0 ≤ (44195 / 28259 : ℝ) * a + (-97100 / 28259 : ℝ) * b + (-7500 / 2569 : ℝ) * m + (33356 / 141295 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-9045 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (34949 / 12845 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-7600 / 2569 : ℝ) * a + (-7600 / 2569 : ℝ) * b + (20000 / 2569 : ℝ) * m + (7600 / 2569 : ℝ) := by linarith
                        have hq1 : 0 ≤ (16645 / 2569 : ℝ) * a + (3800 / 2569 : ℝ) * b + (-10000 / 2569 : ℝ) * m + (-60104 / 12845 : ℝ) := by linarith
                        have hq2 : 0 ≤ (35150 / 2569 : ℝ) * a + (-93300 / 2569 : ℝ) * b + (-92500 / 2569 : ℝ) * m + (13661 / 2569 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-44195 / 2569 : ℝ) * a + (97100 / 2569 : ℝ) * b + (82500 / 2569 : ℝ) * m + (-33356 / 12845 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1
