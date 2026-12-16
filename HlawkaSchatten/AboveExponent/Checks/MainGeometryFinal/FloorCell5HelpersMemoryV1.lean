module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ))
    (hq2 : 0 ≤ (5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-124893 / 8750 : ℝ))
    (hq3 : 0 ≤ (-859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (22789 / 1750 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (-1543 / 140 : ℝ) * a + (-50 / 7 : ℝ) * m + (41903 / 3500 : ℝ), (11341 / 700 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-268161 / 17500 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (-1393 / 100 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (29253 / 2500 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ))
    (hq2 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ))
    (hq3 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-18305 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (30627 / 10480 : ℝ), (-3965 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (21511 / 10480 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (-125 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (27 / 8 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ))
    (hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ))
    (hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ))
    (hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-115 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (241 / 40 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (21515 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-46081 / 12920 : ℝ), (-2175 / 323 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (1903 / 323 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ), (5 / 4 : ℝ) * a + (-21 / 20 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ))
    (hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ))
    (hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (1543 / 140 : ℝ) * a + (-50 / 7 : ℝ) * m + (-1163 / 140 : ℝ), (-11341 / 700 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (10141 / 700 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (1393 / 100 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-1393 / 100 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ))
    (hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ))
    (hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (20585 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-17585 / 4464 : ℝ), (-4775 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (10703 / 4464 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (125 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-149 / 24 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ))
    (hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ))
    (hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ))
    (hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (115 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-67 / 24 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-5 / 4 : ℝ) * a + (5 / 4 : ℝ), (-8215 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (2287 / 5928 : ℝ), (1320 / 247 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-1320 / 247 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ))
    (hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(3675 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (3768 / 4061 : ℝ), (-25 / 4 : ℝ) * a + (-13500 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (95885 / 16244 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 4 : ℝ) * a + (-100 / 31 : ℝ) * b + (-555 / 124 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ))
    (hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ))
    (hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 4 : ℝ) * a + (-100 / 31 : ℝ) * b + (871 / 124 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (3275 / 372 : ℝ) * a + (19100 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-101261 / 11532 : ℝ), (-475 / 186 : ℝ) * a + (-26075 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (23707 / 5766 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ), (25 / 31 : ℝ) * b + (-6 / 31 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ))
    (hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (34875 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-2965 / 9367 : ℝ), (-25 / 4 : ℝ) * a + (-10650 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (199523 / 37468 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (25 / 4 : ℝ) * a + (100 / 29 : ℝ) * b + (-801 / 116 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ))
    (hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ))
    (hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 4 : ℝ) * a + (100 / 29 : ℝ) * b + (533 / 116 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (-25 / 29 : ℝ) * b + (12 / 29 : ℝ), (425 / 52 : ℝ) * a + (-3600 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-172163 / 28652 : ℝ), (-25 / 13 : ℝ) * a + (22125 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-3457 / 7163 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ))
    (hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-10 : ℝ) * b + (6625 / 859 : ℝ) * m + (16057 / 8590 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4750 / 859 : ℝ) * m + (61011 / 17180 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (25 / 4 : ℝ) * a + (2500 / 859 : ℝ) * m + (-21839 / 3436 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ))
    (hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-25 / 4 : ℝ) * a + (2500 / 859 : ℝ) * m + (17675 / 3436 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (3500 / 859 : ℝ) * m + (-51511 / 17180 : ℝ), (-625 / 859 : ℝ) * m + (475 / 1718 : ℝ), (10 : ℝ) * b + (-1625 / 859 : ℝ) * m + (-26467 / 8590 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ))
    (hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (-38575 / 5313 : ℝ) * b + (625 / 5313 : ℝ) * m + (19 / 7 : ℝ), (-25 / 4 : ℝ) * a + (25450 / 5313 : ℝ) * b + (12500 / 5313 : ℝ) * m + (99 / 28 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-2500 / 759 : ℝ) * b + (2500 / 759 : ℝ) * m + (-21 / 4 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ))
    (hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ))
    (hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ))
    (hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (-25 / 4 : ℝ) * a + (-2500 / 759 : ℝ) * b + (2500 / 759 : ℝ) * m + (25 / 4 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (25 / 4 : ℝ) * a + (-16700 / 5313 : ℝ) * b + (-21250 / 5313 : ℝ) * m + (-99 / 28 : ℝ), (325 / 483 : ℝ) * b + (3125 / 483 : ℝ) * m + (-12 / 7 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ), (625 / 759 : ℝ) * b + (-625 / 759 : ℝ) * m + (0 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ))
    (hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ))
    (hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ))
    (hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-34475 / 6732 : ℝ) * a + (1900 / 1683 : ℝ) * b + (-5000 / 1683 : ℝ) * m + (34475 / 6732 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (10925 / 10098 : ℝ) * a + (-15575 / 5049 : ℝ) * b + (-14375 / 5049 : ℝ) * m + (9271 / 10098 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (121475 / 20196 : ℝ) * a + (19850 / 5049 : ℝ) * b + (3125 / 5049 : ℝ) * m + (-141671 / 20196 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ))
    (hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ))
    (hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ))
    (hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-132875 / 20196 : ℝ) * a + (-22700 / 5049 : ℝ) * b + (4375 / 5049 : ℝ) * m + (153071 / 20196 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (11875 / 10098 : ℝ) * a + (26975 / 5049 : ℝ) * b + (-15625 / 5049 : ℝ) * m + (-21973 / 10098 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (49675 / 6732 : ℝ) * a + (1900 / 1683 : ℝ) * b + (-5000 / 1683 : ℝ) * m + (-42943 / 6732 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ), (-475 / 1683 : ℝ) * a + (-475 / 1683 : ℝ) * b + (1250 / 1683 : ℝ) * m + (475 / 1683 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
