module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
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
theorem tetra1 (a b m : ℝ)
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
theorem tetra2 (a b m : ℝ)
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
theorem tetra3 (a b m : ℝ)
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
theorem tetra4 (a b m : ℝ)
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
theorem tetra5 (a b m : ℝ)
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
theorem tetra6 (a b m : ℝ)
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
theorem tetra7 (a b m : ℝ)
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
theorem tetra8 (a b m : ℝ)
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
theorem tetra9 (a b m : ℝ)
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
theorem tetra10 (a b m : ℝ)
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
theorem tetra11 (a b m : ℝ)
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
theorem tetra12 (a b m : ℝ)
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
theorem tetra13 (a b m : ℝ)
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
theorem tetra14 (a b m : ℝ)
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
theorem tetra15 (a b m : ℝ)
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

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell11
