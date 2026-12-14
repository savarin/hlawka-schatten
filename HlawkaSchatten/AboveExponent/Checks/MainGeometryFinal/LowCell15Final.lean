module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
noncomputable def vertices : Fin 10 → Fin 3 → ℝ := ![![(2 / 5 : ℝ), (0 : ℝ), (3 / 5 : ℝ)], ![(2 / 5 : ℝ), (57 / 1250 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (7 / 50 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (8 / 25 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (8 / 25 : ℝ), (18 / 25 : ℝ)], ![(27 / 50 : ℝ), (0 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (209 / 5000 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (703 / 5000 : ℝ), (18 / 25 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (18 / 25 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ))
    (hq1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ))
    (hq2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ))
    (hq3 : 0 ≤ (-1775 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1736 / 171 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1625 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1676 / 171 : ℝ), (470450 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10820 / 1197 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (-91075 / 19551 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (1075 / 399 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ))
    (hq1 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ))
    (hq2 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ))
    (hq3 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5395 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (-164 / 627 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (-12910 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2692 / 627 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (-65 / 33 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-19 / 33 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ))
    (hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ))
    (hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ))
    (hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (-3430 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2284 / 513 : ℝ), (24340 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-3124 / 6669 : ℝ), (-2300 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-391 / 741 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ), (50 / 57 : ℝ) * a + (-20 / 57 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ))
    (hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ))
    (hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ))
    (hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (725 / 221 : ℝ) * a + (-50 / 13 : ℝ) * m + (563 / 884 : ℝ), (-9175 / 15249 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-129281 / 60996 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (75275 / 30498 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-105275 / 121992 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ))
    (hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ))
    (hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ))
    (hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (159225 / 47294 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-196385 / 189176 : ℝ), (-25 / 34 : ℝ) * a + (65 / 136 : ℝ), (-19425 / 23647 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (203641 / 94588 : ℝ), (575 / 221 : ℝ) * a + (50 / 13 : ℝ) * m + (-3059 / 884 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ))
    (hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (3625 / 1261 : ℝ) * b + (-50 / 13 : ℝ) * m + (2332 / 1261 : ℝ), (-4 : ℝ) * a + (-830 / 1261 : ℝ) * b + (50 / 13 : ℝ) * m + (261 / 6305 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (4 : ℝ) * a + (445 / 194 : ℝ) * b + (-1132 / 485 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ))
    (hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-4 : ℝ) * a + (555 / 194 : ℝ) * b + (817 / 485 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (-125 / 194 : ℝ) * b + (20 / 97 : ℝ), (4 : ℝ) * a + (-795 / 1261 : ℝ) * b + (-50 / 13 : ℝ) * m + (2339 / 6305 : ℝ), (2875 / 1261 : ℝ) * b + (50 / 13 : ℝ) * m + (-3151 / 1261 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ))
    (hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-50 / 9 : ℝ) * b + (-3430 / 531 : ℝ) * m + (1401 / 295 : ℝ), (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1882 / 531 : ℝ) * m + (-1192 / 1475 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (4 : ℝ) * a + (-178 / 59 : ℝ) * m + (-313 / 1475 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ))
    (hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ))
    (hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ))
    (hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-51070 / 17759 : ℝ) * m + (372341 / 88795 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-20750 / 17759 : ℝ) * m + (-1370 / 17759 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-4790 / 2537 : ℝ) * m + (-4913 / 12685 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ))
    (hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ))
    (hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-100 / 11 : ℝ) * a + (-6250 / 649 : ℝ) * m + (610 / 59 : ℝ), (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (7377050 / 902759 : ℝ) * m + (-771913 / 82069 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-367150 / 82069 : ℝ) * m + (229423 / 82069 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ))
    (hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-1250 / 343 : ℝ) * b + (79850 / 24353 : ℝ) * m + (-4156 / 3479 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-20854 / 24353 : ℝ) * m + (178331 / 86975 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (4 : ℝ) * a + (178 / 71 : ℝ) * m + (-6044 / 1775 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ))
    (hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ))
    (hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-4 : ℝ) * a + (222 / 71 : ℝ) * m + (619 / 1775 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-30034 / 63687 : ℝ) * m + (-2951168 / 1592175 : ℝ), (-50 / 71 : ℝ) * m + (36 / 71 : ℝ), (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (144850 / 63687 : ℝ) * m + (-66520 / 63687 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ))
    (hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ))
    (hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ))
    (hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-6500 / 2247 : ℝ) * a + (-6500 / 2247 : ℝ) * b + (9550 / 2247 : ℝ) * m + (-883 / 2247 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (-9425 / 2247 : ℝ) * a + (6625 / 2247 : ℝ) * b + (-9425 / 2247 : ℝ) * m + (9425 / 2247 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (1400 / 321 : ℝ) * a + (-6250 / 2247 : ℝ) * b + (-6250 / 2247 : ℝ) * m + (-170 / 2247 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ), (125 / 321 : ℝ) * a + (125 / 321 : ℝ) * b + (125 / 321 : ℝ) * m + (-125 / 321 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ))
    (hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ))
    (hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ))
    (hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(30875 / 9738 : ℝ) * a + (-40625 / 4869 : ℝ) * b + (-50275 / 9738 : ℝ) * m + (27553 / 9738 : ℝ), (-60023 / 9738 : ℝ) * a + (27725 / 4869 : ℝ) * b + (60079 / 9738 : ℝ) * m + (-60191 / 48690 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (8183 / 1623 : ℝ) * a + (-4450 / 1623 : ℝ) * b + (1691 / 1623 : ℝ) * m + (-21439 / 8115 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ))
    (hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ))
    (hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ))
    (hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1764100 / 420357 : ℝ) * a + (-130000 / 60051 : ℝ) * b + (1238450 / 420357 : ℝ) * m + (382927 / 420357 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (1306300 / 420357 : ℝ) * a + (-125000 / 60051 : ℝ) * b + (-1696250 / 420357 : ℝ) * m + (495230 / 420357 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (188425 / 60051 : ℝ) * a + (-68750 / 60051 : ℝ) * b + (188425 / 60051 : ℝ) * m + (-188425 / 60051 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ))
    (hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ))
    (hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ))
    (hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-102925 / 17853 : ℝ) * a + (-156250 / 17853 : ℝ) * b + (59375 / 17853 : ℝ) * m + (46120 / 17853 : ℝ), (1573150 / 232089 : ℝ) * a + (1412500 / 232089 : ℝ) * b + (-1429400 / 232089 : ℝ) * m + (-191977 / 232089 : ℝ), (21850 / 21099 : ℝ) * a + (-57500 / 21099 : ℝ) * b + (103000 / 21099 : ℝ) * m + (-59179 / 21099 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ), (-475 / 1623 : ℝ) * a + (1250 / 1623 : ℝ) * b + (-475 / 1623 : ℝ) * m + (475 / 1623 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-1775 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1736 / 171 : ℝ)
      ·
        have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
        have hq1 : 0 ≤ (-36075 / 6517 : ℝ) * a + (1250 / 343 : ℝ) * b + (-475 / 343 : ℝ) * m + (405 / 133 : ℝ) := by linarith
        have hq2 : 0 ≤ (419000 / 58653 : ℝ) * a + (-1250 / 343 : ℝ) * b + (10000 / 1029 : ℝ) * m + (-10400 / 1197 : ℝ) := by linarith
        have hq3 : 0 ≤ (-1775 / 171 : ℝ) * a + (-25 / 3 : ℝ) * m + (1736 / 171 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
        ·
          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
              have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                  have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                  have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs14 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                  ·
                    by_cases hs15 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                      have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
            have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs20 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ)
      ·
        by_cases hs21 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
          have hq1 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ) := by linarith
          have hq2 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ) := by linarith
          have hq3 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs23 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
          ·
            by_cases hs24 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
              have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs26 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
                have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
                have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs28 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
                ·
                  by_cases hs29 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                    have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                    have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs31 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                      have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs34 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs37 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
            ·
              by_cases hs38 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
                have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
                have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs40 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs42 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                  ·
                    by_cases hs43 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                      have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs45 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                        have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
              have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
              exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs50 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
        ·
          have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
          have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
          have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
          have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs52 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
          ·
            by_cases hs53 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
              have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
              have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs55 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs57 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                ·
                  by_cases hs58 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs60 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs62 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs65 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs67 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs70 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
              have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs72 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs74 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs76 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs78 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                      have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs81 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ)
    ·
      by_cases hs82 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ)
      ·
        by_cases hs83 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
          have hq1 : 0 ≤ (-595 / 209 : ℝ) * a + (25 / 11 : ℝ) * b + (25 / 11 : ℝ) * m + (-47 / 209 : ℝ) := by linarith
          have hq2 : 0 ≤ (-9245 / 4389 : ℝ) * a + (-325 / 77 : ℝ) * b + (225 / 77 : ℝ) * m + (56 / 627 : ℝ) := by linarith
          have hq3 : 0 ≤ (-16760 / 4389 : ℝ) * a + (150 / 77 : ℝ) * b + (-400 / 77 : ℝ) * m + (2912 / 627 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
          ·
            by_cases hs86 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
              have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs88 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
                have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
                have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs90 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
                ·
                  by_cases hs91 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                  ·
                    by_cases hs92 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                      have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                      have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs94 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                      ·
                        by_cases hs95 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                          have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs97 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs99 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs101 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                                have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs103 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs105 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                    exact tetra10 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs107 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                      exact tetra11 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs110 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                        ·
                          by_cases hs111 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                          ·
                            by_cases hs112 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                              have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                              have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                              exact tetra6 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs114 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                                exact tetra7 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs116 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                                  exact tetra8 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs118 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                                    exact tetra9 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs120 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                                    ·
                                      by_cases hs121 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                        exact tetra10 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs123 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                          exact tetra11 a b m hq0 hq1 hq2 hq3
                                        ·
                                          have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                          exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs127 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs129 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                                have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs131 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs133 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                                  ·
                                    by_cases hs134 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                      exact tetra10 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs136 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                        exact tetra11 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                          have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                          exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs141 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                    ·
                      by_cases hs142 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                        have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                        exact tetra5 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs144 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                          have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs146 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs148 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                              have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs150 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                                have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs152 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs155 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                        have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs157 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs159 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs161 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs163 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                              ·
                                by_cases hs164 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs166 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs171 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
            ·
              by_cases hs172 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
                have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
                have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs174 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs176 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs178 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs180 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs182 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                          have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs184 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                            have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs186 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs189 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
              ·
                by_cases hs190 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                  have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                  have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs192 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs194 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs196 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs198 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                          have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs200 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                            have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs202 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs204 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs207 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs209 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs211 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs213 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs215 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                          have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs217 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs220 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
        ·
          by_cases hs221 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
            have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
            have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs223 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
            ·
              by_cases hs224 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
                have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
                have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs226 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs228 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs230 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs232 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs234 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          by_cases hs235 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs237 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs239 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs242 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                            have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs244 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs247 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs249 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  by_cases hs250 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                    have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs254 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
            have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
            have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
            have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs256 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
              have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
              have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs259 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ)
      ·
        by_cases hs260 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ)
        ·
          by_cases hs261 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 57 : ℝ) * a + (-200 / 57 : ℝ) := by linarith
            have hq1 : 0 ≤ (-2950 / 741 : ℝ) * a + (50 / 13 : ℝ) * m + (-131 / 741 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3880 / 513 : ℝ) * a + (-50 / 9 : ℝ) * b + (2464 / 513 : ℝ) := by linarith
            have hq3 : 0 ≤ (18490 / 6669 : ℝ) * a + (50 / 9 : ℝ) * b + (-50 / 13 : ℝ) * m + (-784 / 6669 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs263 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
              have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
              have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs265 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
              ·
                by_cases hs266 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                  have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                  have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs268 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                  ·
                    by_cases hs269 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                      have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs271 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                        have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs273 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                          have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                          have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                          exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs275 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs277 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs279 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs281 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs283 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs285 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs288 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                    ·
                      by_cases hs289 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                        have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs291 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                          have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                          have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                          exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs293 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                            have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs295 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                              have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs297 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs299 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs301 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs303 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs306 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                        have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                        have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs308 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                          have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs310 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                            have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs312 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                            ·
                              by_cases hs313 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs315 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs317 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs319 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs322 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs324 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs326 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs329 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs331 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs333 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                    ·
                      by_cases hs334 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs336 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                          have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs338 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs340 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                              have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                              have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs342 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs344 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs347 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs349 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                        ·
                          have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                          have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs351 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                            have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                            have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs353 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs355 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs357 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs360 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
          ·
            by_cases hs361 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
              have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
              have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs364 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
              have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs366 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
              ·
                by_cases hs367 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs369 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs371 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                      have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                      have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs373 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs375 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                          have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs377 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs379 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs381 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs383 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs385 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs388 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs390 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ)
                  ·
                    by_cases hs391 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs393 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs395 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                          have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs397 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs399 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs401 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs403 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs405 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs408 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs410 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                        have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs412 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs414 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs416 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs418 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs420 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs423 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ)
        ·
          by_cases hs424 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ)
          ·
            have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
            have hq1 : 0 ≤ (48850 / 15249 : ℝ) * a + (5000 / 897 : ℝ) * b + (-1900 / 897 : ℝ) * m + (-40895 / 30498 : ℝ) := by linarith
            have hq2 : 0 ≤ (4075 / 30498 : ℝ) * a + (-5000 / 897 : ℝ) * b + (5350 / 897 : ℝ) * m + (-316867 / 121992 : ℝ) := by linarith
            have hq3 : 0 ≤ (1775 / 442 : ℝ) * a + (-50 / 13 : ℝ) * m + (281 / 1768 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs426 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
            ·
              by_cases hs427 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
                have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
                have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
                have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs430 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
              ·
                by_cases hs431 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                  have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs433 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                    have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs435 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs437 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                        have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                        have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs440 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs442 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs444 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                      have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs447 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ)
          ·
            by_cases hs448 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 17 : ℝ) * a + (325 / 68 : ℝ) := by linarith
              have hq1 : 0 ≤ (1475 / 442 : ℝ) * a + (50 / 13 : ℝ) * m + (-6963 / 1768 : ℝ) := by linarith
              have hq2 : 0 ≤ (97000 / 23647 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (-35850 / 23647 : ℝ) := by linarith
              have hq3 : 0 ≤ (-4075 / 47294 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-50 / 13 : ℝ) * m + (316867 / 189176 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs450 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
              ·
                by_cases hs451 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs453 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                  ·
                    by_cases hs454 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                      have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs456 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs458 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                          have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                          have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                          exact tetra15 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs460 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                            have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs462 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs464 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs466 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs468 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs470 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs473 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs475 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                        have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                        have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs477 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                          have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs479 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs481 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs483 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs485 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs487 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs490 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs492 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs494 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                      have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                      have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                      exact tetra15 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs496 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                        have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs498 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs500 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs502 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs504 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs506 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs509 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ)
            ·
              by_cases hs510 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (285 / 97 : ℝ) * b + (-1232 / 485 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (-35 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-1039 / 6305 : ℝ) := by linarith
                have hq3 : 0 ≤ (8875 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (2072 / 1261 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs512 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
                ·
                  have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                  have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs514 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs516 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs518 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                        have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                        have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                        have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs521 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ)
              ·
                have hq0 : 0 ≤ (-625 / 97 : ℝ) * b + (200 / 97 : ℝ) := by linarith
                have hq1 : 0 ≤ (7375 / 2522 : ℝ) * b + (50 / 13 : ℝ) * m + (-3411 / 1261 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (340 / 97 : ℝ) * b + (717 / 485 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (35 / 2522 : ℝ) * b + (-50 / 13 : ℝ) * m + (1039 / 6305 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs523 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-228 / 59 : ℝ) * m + (262 / 1475 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (50 / 9 : ℝ) * b + (1432 / 531 : ℝ) * m + (-617 / 1475 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-50 / 9 : ℝ) * b + (-3880 / 531 : ℝ) * m + (1516 / 295 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs525 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ)
                  ·
                    by_cases hs526 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 43 : ℝ) * a + (100 / 43 : ℝ) * b + (-6940 / 2537 : ℝ) * m + (32 / 12685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-1600 / 301 : ℝ) * a + (550 / 301 : ℝ) * b + (-66120 / 17759 : ℝ) * m + (406956 / 88795 : ℝ) := by linarith
                      have hq3 : 0 ≤ (900 / 301 : ℝ) * a + (-1250 / 301 : ℝ) * b + (-35800 / 17759 : ℝ) * m + (5553 / 17759 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs528 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                      ·
                        have hq0 : 0 ≤ (500 / 59 : ℝ) * m + (-230 / 59 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 11 : ℝ) * a + (-6800 / 649 : ℝ) * m + (633 / 59 : ℝ) := by linarith
                        have hq3 : 0 ≤ (160000 / 15301 : ℝ) * a + (-5000 / 1391 : ℝ) * b + (6612000 / 902759 : ℝ) * m + (-739920 / 82069 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                        have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                        have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs531 : 0 ≤ (-1900 / 1391 : ℝ) * a + (5000 / 1391 : ℝ) * b + (-436700 / 82069 : ℝ) * m + (261416 / 82069 : ℝ)
                    ·
                      have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                      have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs533 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ)
                      ·
                        by_cases hs534 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (228 / 71 : ℝ) * m + (-6944 / 1775 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-3704 / 24353 : ℝ) * m + (134231 / 86975 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (97000 / 24353 : ℝ) * m + (-5920 / 3479 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs536 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs538 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs540 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                                have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs542 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs545 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 71 : ℝ) * m + (360 / 71 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (189700 / 63687 : ℝ) * m + (-98812 / 63687 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (272 / 71 : ℝ) * m + (-281 / 1775 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (14816 / 63687 : ℝ) * m + (-3758468 / 1592175 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs547 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ)
                          ·
                            have hq0 : 0 ≤ (1250 / 321 : ℝ) * a + (1250 / 321 : ℝ) * b + (1250 / 321 : ℝ) * m + (-1250 / 321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-7375 / 2247 : ℝ) * a + (-7375 / 2247 : ℝ) * b + (8675 / 2247 : ℝ) * m + (-8 / 2247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (425 / 107 : ℝ) * a + (-2375 / 749 : ℝ) * b + (-2375 / 749 : ℝ) * m + (235 / 749 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10300 / 2247 : ℝ) * a + (5750 / 2247 : ℝ) * b + (-10300 / 2247 : ℝ) * m + (10300 / 2247 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs549 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2886 / 541 : ℝ) * a + (-1900 / 541 : ℝ) * b + (722 / 541 : ℝ) * m + (-7938 / 2705 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-57173 / 9738 : ℝ) * a + (23975 / 4869 : ℝ) * b + (62929 / 9738 : ℝ) * m + (-74441 / 48690 : ℝ) := by linarith
                              have hq3 : 0 ≤ (33725 / 9738 : ℝ) * a + (-44375 / 4869 : ℝ) * b + (-47425 / 9738 : ℝ) * m + (24703 / 9738 : ℝ) := by linarith
                              exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs551 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (206000 / 60051 : ℝ) * a + (-115000 / 60051 : ℝ) * b + (206000 / 60051 : ℝ) * m + (-206000 / 60051 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-547025 / 140119 : ℝ) * a + (-58750 / 20017 : ℝ) * b + (453825 / 140119 : ℝ) * m + (86634 / 140119 : ℝ) := by linarith
                                have hq3 : 0 ≤ (1429325 / 420357 : ℝ) * a + (-171250 / 60051 : ℝ) * b + (-1573225 / 420357 : ℝ) * m + (372205 / 420357 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-4750 / 1623 : ℝ) * a + (12500 / 1623 : ℝ) * b + (-4750 / 1623 : ℝ) * m + (4750 / 1623 : ℝ) := by linarith
                                have hq1 : 0 ≤ (28025 / 21099 : ℝ) * a + (-73750 / 21099 : ℝ) * b + (109175 / 21099 : ℝ) * m + (-65354 / 21099 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-97700 / 17853 : ℝ) * a + (-170000 / 17853 : ℝ) * b + (64600 / 17853 : ℝ) * m + (40895 / 17853 : ℝ) := by linarith
                                have hq3 : 0 ≤ (547025 / 77363 : ℝ) * a + (411250 / 77363 : ℝ) * b + (-453825 / 77363 : ℝ) * m + (-86634 / 77363 : ℝ) := by linarith
                                exact tetra15 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
