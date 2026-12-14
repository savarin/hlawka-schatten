module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
noncomputable def vertices : Fin 10 → Fin 3 → ℝ := ![![(3 / 5 : ℝ), (43 / 100 : ℝ), (57 / 5000 : ℝ)], ![(3 / 5 : ℝ), (43 / 100 : ℝ), (23 / 50 : ℝ)], ![(3 / 5 : ℝ), (3 / 5 : ℝ), (19 / 250 : ℝ)], ![(3 / 5 : ℝ), (3 / 5 : ℝ), (23 / 50 : ℝ)], ![(63 / 100 : ℝ), (63 / 100 : ℝ), (247 / 2500 : ℝ)], ![(63 / 100 : ℝ), (63 / 100 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (43 / 100 : ℝ), (817 / 5000 : ℝ)], ![(1 : ℝ), (43 / 100 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (63 / 100 : ℝ), (1197 / 5000 : ℝ)], ![(1 : ℝ), (63 / 100 : ℝ), (23 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ))
    (hq1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ))
    (hq2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ))
    (hq3 : 0 ≤ (-427750 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (447550 / 186169 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-315600 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (380260 / 186169 : ℝ), (2897900 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (6186100 / 3164873 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (-4850 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-659 / 1411 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ))
    (hq1 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ))
    (hq2 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ))
    (hq3 : 0 ≤ (-33045 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-733003 / 270912 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1950 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6150 / 1411 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (21355 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-830923 / 270912 : ℝ), (-16315 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (35675 / 15936 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ), (50 / 83 : ℝ) * a + (-30 / 83 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ))
    (hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ))
    (hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ))
    (hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (27200 / 13347 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-6500 / 13347 : ℝ), (-183055 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (9210293 / 3470220 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (235 / 117 : ℝ) * a + (5 : ℝ) * b + (-9731 / 2340 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ))
    (hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ))
    (hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ))
    (hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (55 / 39 : ℝ) * a + (-5 : ℝ) * b + (1357 / 780 : ℝ), (-50 / 117 : ℝ) * a + (50 / 117 : ℝ), (4135 / 9927 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-509561 / 198540 : ℝ), (16700 / 14339 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-16700 / 14339 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ))
    (hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-105200 / 42617 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (88936 / 42617 : ℝ), (-5 / 2 : ℝ) * a + (-232355 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (9539353 / 5114040 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (5 / 2 : ℝ) * a + (-105 / 38 : ℝ) * b + (-237 / 760 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ))
    (hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 2 : ℝ) * a + (-485 / 114 : ℝ) * b + (9871 / 2280 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (11215 / 2966 : ℝ) * a + (604955 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-12743713 / 3381240 : ℝ), (-1900 / 1483 : ℝ) * a + (-461900 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (260348 / 84531 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ), (50 / 57 : ℝ) * b + (-43 / 114 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ))
    (hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (168725 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-227387 / 155316 : ℝ), (-100 / 37 : ℝ) * a + (981175 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (155147 / 155316 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (100 / 37 : ℝ) * a + (4950 / 1591 : ℝ) * b + (-315 / 86 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ))
    (hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-100 / 37 : ℝ) * a + (9850 / 1591 : ℝ) * b + (-103 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (-50 / 43 : ℝ) * b + (63 / 86 : ℝ), (180600 / 40811 : ℝ) * a + (-7344000 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (14060 / 47429 : ℝ), (-1900 / 1103 : ℝ) * a + (290900 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-153038 / 47429 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ))
    (hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ))
    (hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ))
    (hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-100 / 3 : ℝ) * b + (83000 / 5133 : ℝ) * m + (69613 / 5133 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-77000 / 5133 : ℝ) * m + (-67240 / 5133 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (5000 / 1711 : ℝ) * m + (-2300 / 1711 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ))
    (hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ))
    (hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (51450 / 29087 : ℝ) * m + (142587 / 58174 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (14000 / 29087 : ℝ) * m + (-28683 / 29087 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (5 / 2 : ℝ) * a + (3150 / 1711 : ℝ) * m + (-8031 / 3422 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ))
    (hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-5 / 2 : ℝ) * a + (4850 / 1711 : ℝ) * m + (4093 / 3422 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-2550 / 1711 : ℝ) * m + (45703 / 34220 : ℝ), (-1000 / 1711 : ℝ) * m + (460 / 1711 : ℝ), (5 : ℝ) * b + (4700 / 1711 : ℝ) * m + (-116813 / 34220 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ))
    (hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ))
    (hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (-33175 / 21312 : ℝ) * a + (33175 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ), (-74275 / 7104 : ℝ) * a + (-54175 / 2368 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (2950 / 333 : ℝ) * a + (8150 / 333 : ℝ) * b + (-20 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ))
    (hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ))
    (hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (-4150 / 333 : ℝ) * a + (-6950 / 333 : ℝ) * b + (21 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (402425 / 33411 : ℝ) * a + (260525 / 11137 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ), (-274175 / 100233 : ℝ) * a + (63275 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ), (50 / 111 : ℝ) * a + (-50 / 111 : ℝ) * b + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ))
    (hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ))
    (hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ))
    (hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4869 / 3422 : ℝ) * a + (1843 / 1711 : ℝ) * b + (-4850 / 1711 : ℝ) * m + (4869 / 3422 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (6617 / 3422 : ℝ) * a + (-9524 / 1711 : ℝ) * b + (2550 / 1711 : ℝ) * m + (41623 / 34220 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (1786 / 1711 : ℝ) * a + (10341 / 1711 : ℝ) * b + (-4700 / 1711 : ℝ) * m + (-109293 / 34220 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ))
    (hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ))
    (hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ))
    (hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(64767 / 58174 : ℝ) * a + (-151549 / 29087 : ℝ) * b + (-51450 / 29087 : ℝ) * m + (150819 / 58174 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-80230 / 29087 : ℝ) * a + (176420 / 29087 : ℝ) * b + (-14000 / 29087 : ℝ) * m + (-27563 / 29087 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (10949 / 3422 : ℝ) * a + (1197 / 1711 : ℝ) * b + (-3150 / 1711 : ℝ) * m + (-7527 / 3422 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ))
    (hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ))
    (hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ))
    (hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (31540 / 5133 : ℝ) * a + (-46520 / 1711 : ℝ) * b + (-83000 / 5133 : ℝ) * m + (76253 / 5133 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-1595920 / 189921 : ℝ) * a + (1920460 / 63307 : ℝ) * b + (77000 / 5133 : ℝ) * m + (-73400 / 5133 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ), (241400 / 63307 : ℝ) * a + (-100800 / 63307 : ℝ) * b + (-5000 / 1711 : ℝ) * m + (-1900 / 1711 : ℝ), (-380 / 1711 : ℝ) * a + (-380 / 1711 : ℝ) * b + (1000 / 1711 : ℝ) * m + (380 / 1711 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (43 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-63 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-23 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-427750 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (447550 / 186169 : ℝ)
      ·
        have hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ) := by linarith
        have hq1 : 0 ≤ (-5700 / 1411 : ℝ) * a + (100 / 17 : ℝ) * b + (-149 / 1411 : ℝ) := by linarith
        have hq2 : 0 ≤ (991350 / 3164873 : ℝ) * a + (-100 / 17 : ℝ) * b + (5000 / 2243 : ℝ) * m + (7330030 / 3164873 : ℝ) := by linarith
        have hq3 : 0 ≤ (-427750 / 186169 : ℝ) * a + (-5000 / 2243 : ℝ) * m + (447550 / 186169 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
        have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
        have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs6 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)
      ·
        by_cases hs7 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ) := by linarith
          have hq1 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ) := by linarith
          have hq3 : 0 ≤ (-33045 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-733003 / 270912 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs9 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
          ·
            by_cases hs10 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
            ·
              by_cases hs11 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
                have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
                have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs13 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                  have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                  have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                  have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs15 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                    have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs17 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                    ·
                      by_cases hs18 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ)
                      ·
                        by_cases hs19 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ)
                        ·
                          have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs21 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                            have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs23 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                              have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs25 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                              ·
                                by_cases hs26 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                                  exact tetra8 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs30 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                        ·
                          by_cases hs31 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                            have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs33 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                              have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs35 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs38 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs40 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                            ·
                              by_cases hs41 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs44 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                              ·
                                by_cases hs45 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs47 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                    exact tetra10 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs49 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                      exact tetra11 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs52 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs54 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs57 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                      ·
                        by_cases hs58 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs60 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                            have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs62 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs65 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                          have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs67 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs69 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs71 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs73 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs76 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
              ·
                by_cases hs77 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                  have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                  have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                  have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs79 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs81 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs83 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                        have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs85 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                          have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs87 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs89 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs91 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs93 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs96 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs98 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs100 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs102 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                      ·
                        by_cases hs103 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                          have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs105 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs107 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs109 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                              ·
                                by_cases hs110 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                                ·
                                  by_cases hs111 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                    exact tetra10 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs113 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                      exact tetra11 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                        have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs119 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
            ·
              by_cases hs120 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs122 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs124 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                    have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs126 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs128 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs130 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                        ·
                          by_cases hs131 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs135 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs137 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs139 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                    have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs141 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                    ·
                      by_cases hs142 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs144 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs146 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs148 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                            ·
                              by_cases hs149 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs151 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs154 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs157 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs159 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs161 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs163 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                              have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs166 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
        ·
          by_cases hs167 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
          ·
            by_cases hs168 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
              have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
              have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
              have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs170 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs172 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                ·
                  by_cases hs173 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                    have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs175 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                      have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs177 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                        have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs179 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                          have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs181 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs184 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                    have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs186 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs188 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs190 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs193 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
            ·
              by_cases hs194 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs196 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
                ·
                  by_cases hs197 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs199 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs201 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                        have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs204 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                    have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs206 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                      have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs209 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
              ·
                by_cases hs210 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs212 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                    have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs214 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs216 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs218 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs220 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                          ·
                            by_cases hs221 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs223 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs225 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs227 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs229 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs231 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs235 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                  have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs237 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                  ·
                    by_cases hs238 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                      have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs240 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                        have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs242 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs244 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                          ·
                            by_cases hs245 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs247 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs249 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs251 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs253 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs255 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs258 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                            ·
                              by_cases hs259 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs261 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs263 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs265 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs267 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs270 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs272 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs274 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs276 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs279 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                      have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs281 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs283 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs285 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs287 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs289 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs291 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs293 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs296 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
          ·
            have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
            have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
            have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
            have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs298 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ)
            ·
              have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
              have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
              have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
              have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
              exact tetra14 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs300 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs302 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                ·
                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs304 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                    have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs306 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs308 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                        have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs310 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs312 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ)
                          ·
                            by_cases hs313 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs315 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs317 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs319 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs323 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ)
    ·
      by_cases hs324 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ)
      ·
        by_cases hs325 : 0 ≤ (-33045 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-733003 / 270912 : ℝ)
        ·
          have hq0 : 0 ≤ (500 / 83 : ℝ) * a + (-300 / 83 : ℝ) := by linarith
          have hq1 : 0 ≤ (-19515 / 5312 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (41435 / 15936 : ℝ) := by linarith
          have hq2 : 0 ≤ (-2800 / 1411 : ℝ) * a + (-100 / 17 : ℝ) * b + (6660 / 1411 : ℝ) := by linarith
          have hq3 : 0 ≤ (-33045 / 90304 : ℝ) * a + (11215 / 1632 : ℝ) * b + (-125 / 48 : ℝ) * m + (-733003 / 270912 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs327 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
          ·
            by_cases hs328 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
              have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
              have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
              have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs330 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs332 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs334 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ)
                  ·
                    by_cases hs335 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs337 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                      ·
                        by_cases hs338 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs340 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs342 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs344 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs348 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                    ·
                      by_cases hs349 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                        have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs351 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs353 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs355 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs359 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
            ·
              by_cases hs360 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs362 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs364 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                    have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs366 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
                    ·
                      by_cases hs367 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                      ·
                        by_cases hs368 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs370 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs372 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs374 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs378 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                      ·
                        by_cases hs379 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs381 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs383 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
              have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs388 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
        ·
          have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
          have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
          have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
          have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs390 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
          ·
            by_cases hs391 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
              have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
              have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
              have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs393 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs395 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs397 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                    have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs399 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                      have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs401 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs403 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
            exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs407 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ)
      ·
        by_cases hs408 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ)
        ·
          by_cases hs409 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ)
          ·
            have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
            have hq1 : 0 ≤ (95 / 39 : ℝ) * a + (5 : ℝ) * b + (-3577 / 780 : ℝ) := by linarith
            have hq2 : 0 ≤ (-108905 / 173511 : ℝ) * a + (-5 : ℝ) * b + (5000 / 1483 : ℝ) * m + (7727293 / 3470220 : ℝ) := by linarith
            have hq3 : 0 ≤ (427750 / 173511 : ℝ) * a + (-5000 / 1483 : ℝ) * m + (-158650 / 173511 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs411 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
            ·
              by_cases hs412 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
                have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
                have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
                have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs414 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
                ·
                  by_cases hs415 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ)
                  ·
                    have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs417 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs419 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                      ·
                        by_cases hs420 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs422 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs424 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs426 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs430 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                  ·
                    by_cases hs431 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ)
                    ·
                      have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs433 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                      ·
                        by_cases hs434 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                          have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs436 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs438 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs440 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs444 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                    ·
                      by_cases hs445 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                        have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs447 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                          have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs449 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs451 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                              have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs455 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs457 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                ·
                  have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                  have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs459 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                    have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs461 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                      have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs463 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                        have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs466 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
          ·
            by_cases hs467 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ)
            ·
              have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
              have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
              have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
              have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs469 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs471 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
                ·
                  have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                  have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs473 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                    have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                    have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs476 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
              have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs478 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs480 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                  have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs482 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                    have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs484 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                    ·
                      by_cases hs485 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ)
                      ·
                        by_cases hs486 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (4000 / 111 : ℝ) * b + (-74000 / 5133 : ℝ) * m + (-68620 / 5133 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 3 : ℝ) * b + (86000 / 5133 : ℝ) * m + (68233 / 5133 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs488 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs490 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                            ·
                              by_cases hs491 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs493 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs495 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs497 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs499 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs502 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs504 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs506 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs510 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                      ·
                        by_cases hs511 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ)
                        ·
                          by_cases hs512 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                            have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs514 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs516 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs518 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs520 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs522 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs525 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                          ·
                            by_cases hs526 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs528 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs530 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs532 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs534 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (255460 / 63307 : ℝ) * a + (-86740 / 63307 : ℝ) * b + (-6000 / 1711 : ℝ) * m + (-2280 / 1711 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (32680 / 5133 : ℝ) * a + (-46140 / 1711 : ℝ) * b + (-86000 / 5133 : ℝ) * m + (75113 / 5133 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1553740 / 189921 : ℝ) * a + (1934520 / 63307 : ℝ) * b + (74000 / 5133 : ℝ) * m + (-74540 / 5133 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs537 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs539 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs541 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs544 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                          exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs546 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ)
                          ·
                            by_cases hs547 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25825 / 2368 : ℝ) * a + (-159325 / 7104 : ℝ) * b + (125 / 48 : ℝ) * m + (1901 / 96 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42775 / 21312 : ℝ) * a + (42775 / 21312 : ℝ) * b + (-125 / 48 : ℝ) * m + (115 / 96 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs549 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                              ·
                                have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                                have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs551 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs554 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                              have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs556 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs559 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ)
        ·
          by_cases hs560 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ)
          ·
            have hq0 : 0 ≤ (-500 / 117 : ℝ) * a + (500 / 117 : ℝ) := by linarith
            have hq1 : 0 ≤ (205450 / 129051 : ℝ) * a + (-1900 / 1103 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-205450 / 129051 : ℝ) := by linarith
            have hq2 : 0 ≤ (215 / 117 : ℝ) * a + (-5 : ℝ) * b + (3071 / 2340 : ℝ) := by linarith
            have hq3 : 0 ≤ (108905 / 129051 : ℝ) * a + (7415 / 1103 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-7727293 / 2581020 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs562 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
            ·
              by_cases hs563 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ)
              ·
                have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
                have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
              have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs567 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ)
          ·
            have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-415 / 114 : ℝ) * b + (149 / 2280 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-456655 / 255702 : ℝ) * b + (5000 / 2243 : ℝ) * m + (11468333 / 5114040 : ℝ) := by linarith
            have hq3 : 0 ≤ (-427750 / 127851 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (630065 / 255702 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs569 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ)
            ·
              have hq0 : 0 ≤ (500 / 57 : ℝ) * b + (-215 / 57 : ℝ) := by linarith
              have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (-536050 / 84531 : ℝ) * b + (5000 / 1483 : ℝ) * m + (584465 / 169062 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (-195 / 38 : ℝ) * b + (3577 / 760 : ℝ) := by linarith
              have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (456655 / 169062 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-11468333 / 3381240 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs571 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ)
              ·
                by_cases hs572 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 37 : ℝ) * a + (6800 / 1591 : ℝ) * b + (-189 / 43 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (2651725 / 1436673 : ℝ) * b + (2500 / 903 : ℝ) * m + (41369 / 155316 : ℝ) := by linarith
                  have hq3 : 0 ≤ (213875 / 38829 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-341165 / 155316 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs574 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                    have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs576 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                      have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs578 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                        have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs580 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs582 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                            have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                            have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs584 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                            ·
                              have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                              have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs586 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                                have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                                have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                                have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs589 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ)
                ·
                  have hq0 : 0 ≤ (-500 / 43 : ℝ) * b + (315 / 43 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 1103 : ℝ) * a + (346050 / 47429 : ℝ) * b + (5000 / 1103 : ℝ) * m + (-375565 / 94858 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 37 : ℝ) * a + (11700 / 1591 : ℝ) * b + (-83 / 43 : ℝ) := by linarith
                  have hq3 : 0 ≤ (180600 / 40811 : ℝ) * a + (-5303450 / 1754873 : ℝ) * b + (-5000 / 1103 : ℝ) * m + (-41369 / 94858 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs591 : 0 ≤ (100 / 37 : ℝ) * a + (-100 / 37 : ℝ) * b + (6000 / 1711 : ℝ) * m + (-2760 / 1711 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                    have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs593 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (4150 / 1711 : ℝ) * m + (-8951 / 3422 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-50 / 17 : ℝ) * a + (100 / 17 : ℝ) * b + (31000 / 29087 : ℝ) * m + (-36503 / 29087 : ℝ) := by linarith
                      have hq3 : 0 ≤ (15 / 34 : ℝ) * a + (-100 / 17 : ℝ) * b + (68450 / 29087 : ℝ) * m + (126947 / 58174 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs595 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1711 : ℝ) * m + (4600 / 1711 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 : ℝ) * b + (5700 / 1711 : ℝ) * m + (-126013 / 34220 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (5850 / 1711 : ℝ) * m + (3173 / 3422 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-5 : ℝ) * b + (-1550 / 1711 : ℝ) * m + (36503 / 34220 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs597 : 0 ≤ (2800 / 333 : ℝ) * a + (8300 / 333 : ℝ) * b + (-20 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                          have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                          have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                          exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs599 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ)
                          ·
                            have hq0 : 0 ≤ (500 / 111 : ℝ) * a + (-500 / 111 : ℝ) * b + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-319325 / 100233 : ℝ) * a + (108425 / 100233 : ℝ) * b + (2500 / 903 : ℝ) * m + (950 / 903 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4300 / 333 : ℝ) * a + (-6800 / 333 : ℝ) * b + (21 : ℝ) := by linarith
                            have hq3 : 0 ≤ (129125 / 11137 : ℝ) * a + (796625 / 33411 : ℝ) * b + (-2500 / 903 : ℝ) * m + (-19010 / 903 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs601 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2166 / 1711 : ℝ) * a + (10721 / 1711 : ℝ) * b + (-5700 / 1711 : ℝ) * m + (-116893 / 34220 : ℝ) := by linarith
                              have hq2 : 0 ≤ (7377 / 3422 : ℝ) * a + (-9144 / 1711 : ℝ) * b + (1550 / 1711 : ℝ) * m + (34023 / 34220 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-4109 / 3422 : ℝ) * a + (2223 / 1711 : ℝ) * b + (-5850 / 1711 : ℝ) * m + (4109 / 3422 : ℝ) := by linarith
                              exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-3800 / 1711 : ℝ) * a + (-3800 / 1711 : ℝ) * b + (10000 / 1711 : ℝ) * m + (3800 / 1711 : ℝ) := by linarith
                              have hq1 : 0 ≤ (11709 / 3422 : ℝ) * a + (1577 / 1711 : ℝ) * b + (-4150 / 1711 : ℝ) * m + (-8287 / 3422 : ℝ) := by linarith
                              have hq2 : 0 ≤ (77687 / 58174 : ℝ) * a + (-145089 / 29087 : ℝ) * b + (-68450 / 29087 : ℝ) * m + (137899 / 58174 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-73770 / 29087 : ℝ) * a + (182880 / 29087 : ℝ) * b + (-31000 / 29087 : ℝ) * m + (-34023 / 29087 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
