module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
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
theorem tetra1 (a b m : ℝ)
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
theorem tetra2 (a b m : ℝ)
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
theorem tetra3 (a b m : ℝ)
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
theorem tetra4 (a b m : ℝ)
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
theorem tetra5 (a b m : ℝ)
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
theorem tetra6 (a b m : ℝ)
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
theorem tetra7 (a b m : ℝ)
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
theorem tetra8 (a b m : ℝ)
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
theorem tetra9 (a b m : ℝ)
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
theorem tetra10 (a b m : ℝ)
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
theorem tetra11 (a b m : ℝ)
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
theorem tetra12 (a b m : ℝ)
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
theorem tetra13 (a b m : ℝ)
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
theorem tetra14 (a b m : ℝ)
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
theorem tetra15 (a b m : ℝ)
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

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15
