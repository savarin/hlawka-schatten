module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ))
    (hq1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ))
    (hq2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ))
    (hq3 : 0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-339 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1015 / 264 : ℝ), (3441 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-2533 / 5016 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (-1825 / 836 : ℝ) * a + (100 / 19 : ℝ) * b + (39 / 836 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ))
    (hq1 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ))
    (hq2 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ))
    (hq3 : 0 ≤ (-37365 / 34496 : ℝ) * a + (375 / 98 : ℝ) * b + (-475 / 196 : ℝ) * m + (4115 / 34496 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-75595 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (126317 / 34496 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (-1615 / 3136 : ℝ) * a + (375 / 98 : ℝ) * b + (-475 / 196 : ℝ) * m + (-695 / 3136 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (-685 / 539 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (-29 / 539 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ))
    (hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ))
    (hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ))
    (hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (-2375 / 132 : ℝ) * a + (-100 / 3 : ℝ) * b + (3317 / 132 : ℝ), (4927975 / 296076 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-7004785 / 296076 : ℝ), (-259475 / 98692 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (189125 / 98692 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ), (25 / 44 : ℝ) * a + (-15 / 44 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ))
    (hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ))
    (hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ))
    (hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (122825 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-58425 / 51632 : ℝ), (-950675 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1947251 / 981008 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (1825 / 1064 : ℝ) * a + (100 / 19 : ℝ) * b + (-3169 / 1064 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ))
    (hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ))
    (hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ))
    (hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (1975 / 1064 : ℝ) * a + (-100 / 19 : ℝ) * b + (433 / 1064 : ℝ), (-25 / 56 : ℝ) * a + (25 / 56 : ℝ), (321025 / 1577912 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-2314177 / 1577912 : ℝ), (88475 / 83048 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-88475 / 83048 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ))
    (hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-339 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (5696 / 1725 : ℝ), (-5 / 2 : ℝ) * a + (159 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (473 / 3450 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (5 / 2 : ℝ) * a + (-85 / 23 : ℝ) * b + (-141 / 230 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ))
    (hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ))
    (hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ))
    (hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-115 / 28 : ℝ) * a + (-2239 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (63689 / 16100 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (75 / 28 : ℝ) * a + (-935 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-2213 / 3220 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (10 / 7 : ℝ) * a + (-863 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-1781 / 4025 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ))
    (hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ))
    (hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ))
    (hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (-25 / 6 : ℝ) * a + (-625 / 69 : ℝ) * b + (875 / 138 : ℝ), (14375 / 2766 : ℝ) * a + (436525 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-356041 / 63618 : ℝ), (-475 / 461 : ℝ) * a + (-114775 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (22076 / 10603 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ), (25 / 23 : ℝ) * b + (-6 / 23 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ))
    (hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (471350 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-179961 / 219814 : ℝ), (-5 / 2 : ℝ) * a + (-67610 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (955699 / 549535 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (5 / 2 : ℝ) * a + (170 / 49 : ℝ) * b + (-733 / 245 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ))
    (hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ))
    (hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-5 / 2 : ℝ) * a + (230 / 49 : ℝ) * b + (118 / 245 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (-50 / 49 : ℝ) * b + (43 / 98 : ℝ), (11215 / 2966 : ℝ) * a + (-118690 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-555154 / 363335 : ℝ), (-1900 / 1483 : ℝ) * a + (296650 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-148985 / 145334 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ))
    (hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ))
    (hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-100 / 19 : ℝ) * b + (39500 / 22173 : ℝ) * m + (32011 / 22173 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (-5300 / 22173 : ℝ) * m + (15379 / 44346 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (5 / 2 : ℝ) * a + (1700 / 1167 : ℝ) * m + (-5065 / 2334 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ))
    (hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ))
    (hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ))
    (hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-5 / 2 : ℝ) * a + (2300 / 1167 : ℝ) * m + (3719 / 2334 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-13700 / 22173 : ℝ) * m + (2101 / 44346 : ℝ), (-500 / 1167 : ℝ) * m + (230 / 1167 : ℝ), (100 / 19 : ℝ) * b + (36500 / 22173 : ℝ) * m + (-44798 / 22173 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ))
    (hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ))
    (hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ))
    (hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-26325 / 6692 : ℝ) * a + (-26325 / 6692 : ℝ) * b + (3875 / 1673 : ℝ) * m + (26325 / 6692 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (-2375 / 1673 : ℝ) * a + (32325 / 6692 : ℝ) * b + (-2375 / 1673 : ℝ) * m + (-269 / 3346 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (21825 / 6692 : ℝ) * a + (-5000 / 1673 : ℝ) * b + (-5000 / 1673 : ℝ) * m + (-5095 / 6692 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ), (500 / 1673 : ℝ) * a + (500 / 1673 : ℝ) * b + (500 / 1673 : ℝ) * m + (-500 / 1673 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ))
    (hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ))
    (hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ))
    (hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-22825 / 9278 : ℝ) * a + (23750 / 13917 : ℝ) * b + (-62500 / 13917 : ℝ) * m + (22825 / 9278 : ℝ), (28825 / 9278 : ℝ) * a + (-1671950 / 264423 : ℝ) * b + (737500 / 264423 : ℝ) * m + (-148721 / 176282 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (3650 / 4639 : ℝ) * a + (533250 / 88141 : ℝ) * b + (-182500 / 88141 : ℝ) * m + (-180686 / 88141 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ))
    (hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ))
    (hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ))
    (hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-1914725 / 797908 : ℝ) * a + (768050 / 199477 : ℝ) * b + (-190000 / 199477 : ℝ) * m + (717863 / 797908 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (955925 / 797908 : ℝ) * a + (-1007750 / 199477 : ℝ) * b + (-400000 / 199477 : ℝ) * m + (1038845 / 797908 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (525650 / 199477 : ℝ) * a + (525650 / 199477 : ℝ) * b + (-162500 / 199477 : ℝ) * m + (-525650 / 199477 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ))
    (hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ))
    (hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ))
    (hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (90250 / 13917 : ℝ) * a + (-124550 / 4639 : ℝ) * b + (-237500 / 13917 : ℝ) * m + (36409 / 4639 : ℝ), (-229565 / 27834 : ℝ) * a + (127970 / 4639 : ℝ) * b + (210500 / 13917 : ℝ) * m + (-56463 / 9278 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ), (29655 / 9278 : ℝ) * a + (3230 / 4639 : ℝ) * b + (-8500 / 4639 : ℝ) * m + (-20377 / 9278 : ℝ), (-950 / 4639 : ℝ) * a + (-950 / 4639 : ℝ) * b + (2500 / 4639 : ℝ) * m + (950 / 4639 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
