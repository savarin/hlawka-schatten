module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ))
    (hq1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ))
    (hq2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ))
    (hq3 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-3 : ℝ) * a + (-25 / 7 : ℝ) * m + (167 / 35 : ℝ), (1427 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2776 / 525 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (-2267 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (1846 / 525 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ))
    (hq1 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ))
    (hq2 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ))
    (hq3 : 0 ≤ (-1007 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (5132 / 1715 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1051 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3051 / 1715 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (-321 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (4446 / 1715 : ℝ), (-3 : ℝ) * a + (25 / 7 : ℝ) * m + (-48 / 35 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ), (1 : ℝ) * a + (-2 / 5 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ))
    (hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ))
    (hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (3 : ℝ) * a + (-25 / 7 : ℝ) * m + (227 / 140 : ℝ), (-479 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-180911 / 51100 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (1209 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-2417 / 7300 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ))
    (hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ))
    (hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (859 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-1501 / 17940 : ℝ), (-1 : ℝ) * a + (13 / 20 : ℝ), (-261 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (295753 / 125580 : ℝ), (3 : ℝ) * a + (25 / 7 : ℝ) * m + (-633 / 140 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ))
    (hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (2500 / 579 : ℝ) * b + (-25 / 7 : ℝ) * m + (8875 / 4053 : ℝ), (-4 : ℝ) * a + (-2500 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-31058 / 60795 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (4 : ℝ) * a + (2500 / 579 : ℝ) * b + (-8632 / 2895 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ))
    (hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-4 : ℝ) * a + (2500 / 579 : ℝ) * b + (3527 / 2895 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (-2500 / 1737 : ℝ) * b + (800 / 1737 : ℝ), (4 : ℝ) * a + (-2500 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (87058 / 60795 : ℝ), (2500 / 579 : ℝ) * b + (25 / 7 : ℝ) * m + (-16022 / 4053 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ))
    (hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1250 / 343 : ℝ) * b + (-26275 / 19208 : ℝ) * m + (20659 / 9604 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-8025 / 19208 : ℝ) * m + (83297 / 48020 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (4 : ℝ) * a + (-75 / 28 : ℝ) * m + (23 / 70 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ))
    (hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ))
    (hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 : ℝ) * a + (-75 / 28 : ℝ) * m + (317 / 70 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (72775 / 25116 : ℝ) * m + (-268699 / 62790 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ), (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-117625 / 25116 : ℝ) * m + (49793 / 12558 : ℝ), (25 / 28 : ℝ) * m + (-9 / 14 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ))
    (hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ))
    (hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-125 / 21 : ℝ) * b + (2195 / 784 : ℝ) * m + (-2105 / 2352 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-795 / 784 : ℝ) * m + (20101 / 11760 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (4 : ℝ) * a + (75 / 28 : ℝ) * m + (-599 / 140 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ))
    (hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ))
    (hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-4 : ℝ) * a + (75 / 28 : ℝ) * m + (-11 / 140 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (-1255 / 2044 : ℝ) * m + (-10077 / 10220 : ℝ), (-25 / 28 : ℝ) * m + (25 / 28 : ℝ), (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (4905 / 2044 : ℝ) * m + (-4905 / 2044 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ))
    (hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ))
    (hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ))
    (hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(950 / 579 : ℝ) * a + (-2500 / 579 : ℝ) * b + (-7825 / 4053 : ℝ) * m + (7825 / 4053 : ℝ), (-7898 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (36775 / 12159 : ℝ) * m + (-25808 / 60795 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (3266 / 579 : ℝ) * a + (-2500 / 579 : ℝ) * b + (950 / 579 : ℝ) * m + (-9382 / 2895 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ))
    (hq1 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (70025 / 12159 : ℝ) * m + (-57866 / 12159 : ℝ))
    (hq2 : 0 ≤ (-3148 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (3581 / 8685 : ℝ))
    (hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1366 / 579 : ℝ) * a + (-2500 / 579 : ℝ) * b + (950 / 579 : ℝ) * m + (2777 / 2895 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (5998 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-50075 / 12159 : ℝ) * m + (92308 / 60795 : ℝ), (950 / 579 : ℝ) * a + (-2500 / 579 : ℝ) * b + (21125 / 4053 : ℝ) * m + (-17072 / 4053 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ), (-950 / 1737 : ℝ) * a + (2500 / 1737 : ℝ) * b + (-950 / 1737 : ℝ) * m + (950 / 1737 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
