module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(2 / 5 : ℝ), (57 / 1250 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (19 / 125 : ℝ), (1 : ℝ)], ![(2 / 5 : ℝ), (8 / 25 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (8 / 25 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (703 / 5000 : ℝ), (18 / 25 : ℝ)], ![(13 / 20 : ℝ), (247 / 1000 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (18 / 25 : ℝ)], ![(13 / 20 : ℝ), (8 / 25 : ℝ), (1 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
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
private theorem tetra1 (a b m : ℝ)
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
private theorem tetra2 (a b m : ℝ)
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
private theorem tetra3 (a b m : ℝ)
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
private theorem tetra4 (a b m : ℝ)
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
private theorem tetra5 (a b m : ℝ)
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
private theorem tetra6 (a b m : ℝ)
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
private theorem tetra7 (a b m : ℝ)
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
private theorem tetra8 (a b m : ℝ)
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
private theorem tetra9 (a b m : ℝ)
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
private theorem tetra10 (a b m : ℝ)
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
private theorem tetra11 (a b m : ℝ)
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

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (18 / 25 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ)
      ·
        have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
        have hq1 : 0 ≤ (-2687 / 420 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 42 : ℝ) * m + (2056 / 525 : ℝ) := by linarith
        have hq2 : 0 ≤ (1007 / 420 : ℝ) * a + (-125 / 21 : ℝ) * b + (35 / 6 : ℝ) * m + (-2566 / 525 : ℝ) := by linarith
        have hq3 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
        ·
          have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
          have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
          exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
            ·
              by_cases hs9 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by linarith
                have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                exact tetra2 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs11 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
                ·
                  have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                  have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
                  have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                    exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
              have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs17 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
              have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
              have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs19 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs22 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
      ·
        by_cases hs23 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
        ·
          have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
          have hq2 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1007 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (5132 / 1715 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
          have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
          have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
          exact tetra4 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs26 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
        ·
          by_cases hs27 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by linarith
            have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs29 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
            ·
              by_cases hs30 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
              ·
                have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
                have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs33 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
              ·
                by_cases hs34 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
                ·
                  have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs36 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs38 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
                    ·
                      have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs41 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
                ·
                  have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs43 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
                  ·
                    have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs46 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
            have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
            have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs48 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
              have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs50 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs52 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs55 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ)
    ·
      by_cases hs56 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ)
      ·
        by_cases hs57 : 0 ≤ (-1007 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (5132 / 1715 : ℝ)
        ·
          have hq0 : 0 ≤ (8 : ℝ) * a + (-16 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
          have hq2 : 0 ≤ (-1737 / 686 : ℝ) * a + (-1250 / 343 : ℝ) * b + (3737 / 1715 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1007 / 686 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25 / 7 : ℝ) * m + (5132 / 1715 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs59 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
          ·
            have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by linarith
            have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by linarith
            have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
              ·
                by_cases hs63 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ)
                ·
                  have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                  have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
                  have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs65 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
                  ·
                    by_cases hs66 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                      have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs68 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                        have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs70 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs72 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                          ·
                            have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs74 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs76 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs79 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
                    ·
                      by_cases hs80 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ)
                      ·
                        by_cases hs81 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs83 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                          ·
                            have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs85 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                            ·
                              have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs87 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs89 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs92 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs94 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                          ·
                            have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs96 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs98 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                                have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs102 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
                ·
                  by_cases hs103 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                    have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs105 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs107 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                      ·
                        have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs109 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                        ·
                          have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs111 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                            have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs114 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs116 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                    ·
                      have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs118 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                      ·
                        have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs120 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs122 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                            have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                            have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                            have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
              have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
              exact tetra10 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs126 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
        ·
          by_cases hs127 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
          ·
            by_cases hs128 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by linarith
              have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs130 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
              ·
                have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs132 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
                ·
                  have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                  have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs134 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs136 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs138 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                      ·
                        have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                        have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs140 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
            have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs144 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
          ·
            by_cases hs145 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
              have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
              have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs147 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs149 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ)
                ·
                  have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                  have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                  exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs151 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs153 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                    ·
                      have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs155 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs157 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10748 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (-32896 / 8685 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (-16825 / 12159 : ℝ) * m + (16825 / 12159 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs160 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ)
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
              have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs162 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
              ·
                have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
                have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
                have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs164 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ)
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs166 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                  ·
                    have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                    have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs168 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (125 / 21 : ℝ) * b + (-95 / 784 : ℝ) * m + (9601 / 11760 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-125 / 21 : ℝ) * b + (2895 / 784 : ℝ) * m + (-4205 / 2352 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-50 / 7 : ℝ) * m + (50 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-380 / 73 : ℝ) * a + (1000 / 73 : ℝ) * b + (3365 / 1022 : ℝ) * m + (-3365 / 1022 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
                      have hq3 : 0 ≤ (672 / 73 : ℝ) * a + (-1000 / 73 : ℝ) * b + (285 / 1022 : ℝ) * m + (-9601 / 5110 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs171 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ)
      ·
        by_cases hs172 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ)
        ·
          have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
          have hq1 : 0 ≤ (1574 / 365 : ℝ) * a + (1000 / 73 : ℝ) * b + (-380 / 73 : ℝ) * m + (-3581 / 3650 : ℝ) := by linarith
          have hq2 : 0 ≤ (-114 / 365 : ℝ) * a + (-1000 / 73 : ℝ) * b + (4485 / 511 : ℝ) * m + (-107063 / 25550 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
          exact tetra2 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs174 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
          ·
            by_cases hs175 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ)
            ·
              have hq0 : 0 ≤ (-8 : ℝ) * a + (26 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ) := by linarith
              have hq2 : 0 ≤ (1158 / 299 : ℝ) * a + (-5000 / 897 : ℝ) * b + (-6581 / 8970 : ℝ) := by linarith
              have hq3 : 0 ≤ (38 / 299 : ℝ) * a + (5000 / 897 : ℝ) * b + (-25 / 7 : ℝ) * m + (107063 / 62790 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
            have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
            exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs179 : 0 ≤ (4 : ℝ) * a + (25 / 7 : ℝ) * m + (-181 / 35 : ℝ)
        ·
          have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
          have hq1 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (70025 / 12159 : ℝ) * m + (-57866 / 12159 : ℝ) := by linarith
          have hq2 : 0 ≤ (-3148 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (3581 / 8685 : ℝ) := by linarith
          have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
          exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs181 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ)
          ·
            have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
            have hq1 : 0 ≤ (4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (-29896 / 8685 : ℝ) := by linarith
            have hq2 : 0 ≤ (-4 : ℝ) * a + (25 / 7 : ℝ) * m + (-34 / 35 : ℝ) := by linarith
            have hq3 : 0 ≤ (10000 / 1737 : ℝ) * b + (-25 / 7 : ℝ) * m + (21025 / 12159 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs183 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ)
            ·
              have hq0 : 0 ≤ (-20000 / 1737 : ℝ) * b + (6400 / 1737 : ℝ) := by linarith
              have hq1 : 0 ≤ (10000 / 1737 : ℝ) * b + (25 / 7 : ℝ) * m + (-53666 / 12159 : ℝ) := by linarith
              have hq2 : 0 ≤ (-4 : ℝ) * a + (10000 / 1737 : ℝ) * b + (6581 / 8685 : ℝ) := by linarith
              have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs185 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ)
              ·
                have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                have hq2 : 0 ≤ (-4 : ℝ) * a + (1250 / 343 : ℝ) * b + (-25175 / 19208 : ℝ) * m + (114167 / 48020 : ℝ) := by linarith
                have hq3 : 0 ≤ (-1250 / 343 : ℝ) * b + (-43425 / 19208 : ℝ) * m + (26833 / 9604 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs187 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ)
                ·
                  have hq0 : 0 ≤ (50 / 7 : ℝ) * m + (-36 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-1900 / 897 : ℝ) * a + (5000 / 897 : ℝ) * b + (-70025 / 12558 : ℝ) * m + (28933 / 6279 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-4 : ℝ) * a + (-25 / 7 : ℝ) * m + (181 / 35 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5488 / 897 : ℝ) * a + (-5000 / 897 : ℝ) * b + (25175 / 12558 : ℝ) * m + (-114167 / 31395 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-7600 / 1737 : ℝ) * a + (20000 / 1737 : ℝ) * b + (-7600 / 1737 : ℝ) * m + (7600 / 1737 : ℝ) := by linarith
                  have hq1 : 0 ≤ (3800 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (70025 / 12159 : ℝ) * m + (-57866 / 12159 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-3148 / 1737 : ℝ) * a + (-10000 / 1737 : ℝ) * b + (3800 / 1737 : ℝ) * m + (3581 / 8685 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4 : ℝ) * a + (-25 / 7 : ℝ) * m + (34 / 35 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell16
