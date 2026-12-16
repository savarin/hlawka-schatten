module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-125 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (11 / 4 : ℝ))
    (hq2 : 0 ≤ (6025 / 2472 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (7643 / 2472 : ℝ))
    (hq3 : 0 ≤ (-3725 / 824 : ℝ) * a + (-1250 / 309 : ℝ) * m + (13987 / 2472 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4875 / 1648 : ℝ) * a + (-1250 / 309 : ℝ) * m + (21485 / 4944 : ℝ), (19775 / 4944 : ℝ) * a + (-25 / 3 : ℝ) * b + (1250 / 309 : ℝ) * m + (8797 / 4944 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-425 / 48 : ℝ) * a + (25 / 3 : ℝ) * b + (23 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-14975 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (13187 / 2016 : ℝ))
    (hq2 : 0 ≤ (-25 / 12 : ℝ) * a + (-25 / 3 : ℝ) * b + (35 / 4 : ℝ))
    (hq3 : 0 ≤ (-6025 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-7643 / 2016 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 48 : ℝ) * a + (-25 / 3 : ℝ) * b + (119 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (-2875 / 2016 : ℝ) * a + (2575 / 252 : ℝ) * b + (-625 / 126 : ℝ) * m + (-10289 / 2016 : ℝ), (-11825 / 2016 : ℝ) * a + (-475 / 252 : ℝ) * b + (625 / 126 : ℝ) * m + (10541 / 2016 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ), (25 / 16 : ℝ) * a + (-21 / 16 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (125 / 28 : ℝ) * a + (25 / 7 : ℝ) * b + (-197 / 28 : ℝ))
    (hq2 : 0 ≤ (26625 / 13048 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (-12225 / 13048 : ℝ))
    (hq3 : 0 ≤ (11175 / 1864 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-6575 / 1864 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (16525 / 3728 : ℝ) * a + (-1250 / 233 : ℝ) * m + (-7325 / 3728 : ℝ), (12475 / 26096 : ℝ) * a + (-25 / 7 : ℝ) * b + (1250 / 233 : ℝ) * m + (16325 / 26096 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (325 / 112 : ℝ) * a + (25 / 7 : ℝ) * b + (-613 / 112 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (295 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-295 / 32 : ℝ))
    (hq2 : 0 ≤ (225 / 28 : ℝ) * a + (-25 / 7 : ℝ) * b + (-125 / 28 : ℝ))
    (hq3 : 0 ≤ (-1065 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (489 / 224 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (725 / 112 : ℝ) * a + (-25 / 7 : ℝ) * b + (-325 / 112 : ℝ), (-25 / 16 : ℝ) * a + (25 / 16 : ℝ), (-1415 / 224 : ℝ) * a + (233 / 28 : ℝ) * b + (-25 / 2 : ℝ) * m + (839 / 224 : ℝ), (245 / 32 : ℝ) * a + (-19 / 4 : ℝ) * b + (25 / 2 : ℝ) * m + (-245 / 32 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-5 : ℝ) * b + (-33 / 20 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-285 / 206 : ℝ) * b + (1250 / 309 : ℝ) * m + (33281 / 6180 : ℝ))
    (hq3 : 0 ≤ (-745 / 206 : ℝ) * b + (-1250 / 309 : ℝ) * m + (6898 / 1545 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-975 / 412 : ℝ) * b + (-1250 / 309 : ℝ) * m + (2203 / 618 : ℝ), (-25 / 4 : ℝ) * a + (-55 / 412 : ℝ) * b + (1250 / 309 : ℝ) * m + (27719 / 6180 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (25 / 4 : ℝ) * a + (-15 / 4 : ℝ) * b + (-51 / 20 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * b + (-36 / 5 : ℝ))
    (hq1 : 0 ≤ (-475 / 233 : ℝ) * a + (-3185 / 466 : ℝ) * b + (1250 / 233 : ℝ) * m + (6398 / 1165 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-5 : ℝ) * b + (197 / 20 : ℝ))
    (hq3 : 0 ≤ (7725 / 932 : ℝ) * a + (855 / 466 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-33281 / 4660 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-15 / 4 : ℝ) * b + (179 / 20 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (7725 / 932 : ℝ) * a + (2875 / 932 : ℝ) * b + (-1250 / 233 : ℝ) * m + (-7495 / 932 : ℝ), (-475 / 233 : ℝ) * a + (-5205 / 932 : ℝ) * b + (1250 / 233 : ℝ) * m + (10699 / 2330 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ), (5 / 4 : ℝ) * b + (-9 / 10 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (-13987 / 1788 : ℝ))
    (hq2 : 0 ≤ (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-5000 / 1341 : ℝ) * m + (42725 / 5364 : ℝ))
    (hq3 : 0 ≤ (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (12500 / 1341 : ℝ) * m + (-5750 / 1341 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (25 / 3 : ℝ) * a + (-25 / 3 : ℝ) * b + (10625 / 1341 : ℝ) * m + (-9775 / 2682 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-175 / 12 : ℝ) * a + (25 / 3 : ℝ) * b + (-6875 / 1341 : ℝ) * m + (46175 / 5364 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (25 / 4 : ℝ) * a + (625 / 149 : ℝ) * m + (-4279 / 596 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-5000 / 447 : ℝ) * m + (2300 / 447 : ℝ))
    (hq1 : 0 ≤ (25 / 7 : ℝ) * b + (12500 / 3129 : ℝ) * m + (-13796 / 3129 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (2500 / 447 : ℝ) * m + (6575 / 1788 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (5000 / 3129 : ℝ) * m + (-42725 / 12516 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-25 / 4 : ℝ) * a + (625 / 149 : ℝ) * m + (2575 / 596 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (25 / 4 : ℝ) * a + (-25 / 7 : ℝ) * b + (625 / 3129 : ℝ) * m + (-34675 / 12516 : ℝ), (-625 / 447 : ℝ) * m + (575 / 894 : ℝ), (25 / 7 : ℝ) * b + (8125 / 3129 : ℝ) * m + (-23567 / 6258 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (5 / 4 : ℝ) * a + (5 : ℝ) * b + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-1145 / 168 : ℝ) * a + (95 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ))
    (hq3 : 0 ≤ (-745 / 168 : ℝ) * a + (745 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (-535 / 168 : ℝ) * a + (535 / 168 : ℝ) * b + (-625 / 126 : ℝ) * m + (575 / 252 : ℝ), (-935 / 168 : ℝ) * a + (-115 / 168 : ℝ) * b + (625 / 126 : ℝ) * m + (250 / 63 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 2 : ℝ) * a + (15 / 4 : ℝ) * b + (-21 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-10 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-637 / 40 : ℝ) * a + (257 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ))
    (hq2 : 0 ≤ (-45 / 4 : ℝ) * a + (5 : ℝ) * b + (25 / 4 : ℝ))
    (hq3 : 0 ≤ (687 / 40 : ℝ) * a + (-57 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (-10 : ℝ) * a + (15 / 4 : ℝ) * b + (25 / 4 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (5 / 4 : ℝ) * a + (-5 / 4 : ℝ) * b + (0 : ℝ), (737 / 40 : ℝ) * a + (-107 / 40 : ℝ) * b + (-25 / 2 : ℝ) * m + (-10 : ℝ), (-587 / 40 : ℝ) * a + (207 / 40 : ℝ) * b + (25 / 2 : ℝ) * m + (19 / 4 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ))
    (hq1 : 0 ≤ (4750 / 3129 : ℝ) * a + (2275 / 447 : ℝ) * b + (-12500 / 3129 : ℝ) * m + (-1828 / 447 : ℝ))
    (hq2 : 0 ≤ (85825 / 12516 : ℝ) * a + (-1325 / 447 : ℝ) * b + (-5000 / 3129 : ℝ) * m + (-5875 / 1788 : ℝ))
    (hq3 : 0 ≤ (-7375 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (7375 / 1788 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2775 / 596 : ℝ) * a + (475 / 298 : ℝ) * b + (-625 / 149 : ℝ) * m + (2775 / 596 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (79175 / 12516 : ℝ) * a + (-3125 / 894 : ℝ) * b + (-625 / 3129 : ℝ) * m + (-4925 / 1788 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (6175 / 6258 : ℝ) * a + (4075 / 894 : ℝ) * b + (-8125 / 3129 : ℝ) * m + (-3181 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-1900 / 447 : ℝ) * a + (-1900 / 447 : ℝ) * b + (5000 / 447 : ℝ) * m + (1900 / 447 : ℝ))
    (hq1 : 0 ≤ (14975 / 1788 : ℝ) * a + (950 / 447 : ℝ) * b + (-2500 / 447 : ℝ) * m + (-13187 / 1788 : ℝ))
    (hq2 : 0 ≤ (15925 / 1341 : ℝ) * a + (-6425 / 1341 : ℝ) * b + (-12500 / 1341 : ℝ) * m + (-4750 / 1341 : ℝ))
    (hq3 : 0 ≤ (-85825 / 5364 : ℝ) * a + (9275 / 1341 : ℝ) * b + (5000 / 1341 : ℝ) * m + (41125 / 5364 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(30425 / 2682 : ℝ) * a + (-14275 / 2682 : ℝ) * b + (-10625 / 1341 : ℝ) * m + (-8075 / 2682 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-88675 / 5364 : ℝ) * a + (17125 / 2682 : ℝ) * b + (6875 / 1341 : ℝ) * m + (43975 / 5364 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ), (4675 / 596 : ℝ) * a + (475 / 298 : ℝ) * b + (-625 / 149 : ℝ) * m + (-4079 / 596 : ℝ), (-475 / 894 : ℝ) * a + (-475 / 894 : ℝ) * b + (625 / 447 : ℝ) * m + (475 / 894 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell7
