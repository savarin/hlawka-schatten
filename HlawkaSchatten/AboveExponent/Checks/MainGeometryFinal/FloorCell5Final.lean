module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
noncomputable def vertices : Fin 10 → Fin 3 → ℝ := ![![(21 / 25 : ℝ), (6 / 25 : ℝ), (19 / 625 : ℝ)], ![(21 / 25 : ℝ), (6 / 25 : ℝ), (6 / 25 : ℝ)], ![(21 / 25 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(21 / 25 : ℝ), (12 / 25 : ℝ), (76 / 625 : ℝ)], ![(21 / 25 : ℝ), (12 / 25 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (57 / 625 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (6 / 25 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (19 / 50 : ℝ)], ![(1 : ℝ), (12 / 25 : ℝ), (114 / 625 : ℝ)], ![(1 : ℝ), (12 / 25 : ℝ), (19 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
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
private theorem tetra1 (a b m : ℝ)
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
private theorem tetra2 (a b m : ℝ)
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
private theorem tetra3 (a b m : ℝ)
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
private theorem tetra4 (a b m : ℝ)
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
private theorem tetra5 (a b m : ℝ)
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
private theorem tetra6 (a b m : ℝ)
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
private theorem tetra7 (a b m : ℝ)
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
private theorem tetra8 (a b m : ℝ)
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
private theorem tetra9 (a b m : ℝ)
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
private theorem tetra10 (a b m : ℝ)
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
private theorem tetra11 (a b m : ℝ)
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
private theorem tetra12 (a b m : ℝ)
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
private theorem tetra13 (a b m : ℝ)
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
private theorem tetra14 (a b m : ℝ)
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
private theorem tetra15 (a b m : ℝ)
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

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (21 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-12 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  by_cases hs1 : 0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-124893 / 8750 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (22789 / 1750 : ℝ)
      ·
        have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
        have hq1 : 0 ≤ (-759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (15939 / 1250 : ℝ) := by linarith
        have hq2 : 0 ≤ (5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (-124893 / 8750 : ℝ) := by linarith
        have hq3 : 0 ≤ (-859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (22789 / 1750 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
        ·
          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
              have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
              have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
              ·
                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
                ·
                  by_cases hs13 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                    exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                    ·
                      by_cases hs16 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                        have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                        have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                        exact tetra5 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs18 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                          have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs20 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs22 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs25 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                        have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs27 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs29 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs32 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs34 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs36 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs38 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs41 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
            ·
              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs43 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs45 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs47 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                    have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                    exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs49 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs51 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs54 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
      ·
        by_cases hs55 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ) := by linarith
          have hq2 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ) := by linarith
          have hq3 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs57 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
          ·
            by_cases hs58 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
              have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
              have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs61 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              by_cases hs62 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
                have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs64 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
                ·
                  by_cases hs65 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                    have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                    have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs67 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                    ·
                      by_cases hs68 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                        have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                        have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                        exact tetra5 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs70 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs72 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs74 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs77 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                      ·
                        by_cases hs78 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                          have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs80 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs82 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs84 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs87 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs89 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs91 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                              have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                              have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs94 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs96 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      by_cases hs97 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                        have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs99 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs101 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                            have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                            have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs103 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs105 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs107 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  by_cases hs108 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs110 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs112 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs114 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                          exact tetra14 a b m hq0 hq1 hq2 hq3
                                        ·
                                          have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                          exact tetra15 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs118 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs120 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                        ·
                          by_cases hs121 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs123 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                              have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                              have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs126 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs128 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs130 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                              ·
                                by_cases hs131 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ)
                                ·
                                  by_cases hs132 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs134 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs136 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs138 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                          exact tetra14 a b m hq0 hq1 hq2 hq3
                                        ·
                                          have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                          exact tetra15 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs141 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs143 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs145 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
              have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
              have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
              have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs150 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
        ·
          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
          have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs152 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
          ·
            by_cases hs153 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
              have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs155 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                by_cases hs156 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs158 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                  ·
                    by_cases hs159 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                      have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                      have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                      have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs162 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs164 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs166 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                        ·
                          by_cases hs167 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs169 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                              have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                              have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                          have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                          have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                          exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs173 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs175 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs177 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs179 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                        have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                        have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs181 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs183 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs185 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                            ·
                              by_cases hs186 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs188 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs190 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs192 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs195 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ)
                              ·
                                by_cases hs196 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs198 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs200 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs203 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs205 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs208 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
              have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
              have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs210 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs212 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                  have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs214 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                    have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                    have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs217 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ)
    ·
      by_cases hs218 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ)
      ·
        by_cases hs219 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ)
        ·
          have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
          have hq1 : 0 ≤ (-155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (177 / 40 : ℝ) := by linarith
          have hq2 : 0 ≤ (-11825 / 6288 : ℝ) * a + (-10925 / 1572 : ℝ) * b + (625 / 131 : ℝ) * m + (6503 / 2096 : ℝ) := by linarith
          have hq3 : 0 ≤ (-26165 / 6288 : ℝ) * a + (4375 / 1572 : ℝ) * b + (-625 / 131 : ℝ) * m + (41631 / 10480 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs221 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
          ·
            by_cases hs222 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ)
            ·
              have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
              have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
              have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs224 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
                have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs226 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs228 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                  ·
                    by_cases hs229 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                    ·
                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs231 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs233 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs235 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                          ·
                            by_cases hs236 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs238 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs240 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs242 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs245 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs247 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                              ·
                                by_cases hs248 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs250 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs255 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs257 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                by_cases hs258 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs260 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs262 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      by_cases hs263 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                        have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs265 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                        ·
                          have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs267 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs269 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs271 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs273 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs276 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        by_cases hs277 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                        ·
                          by_cases hs278 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                            have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs280 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                              have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs282 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                                have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs284 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs286 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs289 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs291 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs293 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs295 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs298 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs300 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs302 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs305 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs307 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs309 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs311 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs313 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs315 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs317 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs320 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
        ·
          by_cases hs321 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
            have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
            have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs323 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              by_cases hs324 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
                have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs326 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
                ·
                  by_cases hs327 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                    have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                    have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs329 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                      have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                      have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs331 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs333 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs335 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs337 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs339 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs342 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs344 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs346 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs348 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs351 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
              ·
                by_cases hs352 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs354 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs356 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs358 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs360 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs362 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs364 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs367 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs369 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs371 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs373 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs376 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
          ·
            by_cases hs377 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
              have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs379 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
              ·
                by_cases hs380 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs382 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs384 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                    ·
                      by_cases hs385 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs387 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                          have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs389 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs391 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                              have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs393 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs396 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs398 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs400 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs402 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs405 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs407 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                  ·
                    by_cases hs408 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs410 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs412 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs415 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs417 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs420 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
              have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
              have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs422 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs424 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ)
                ·
                  by_cases hs425 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs427 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs429 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs432 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs434 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                      have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                      have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs437 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ)
      ·
        by_cases hs438 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ)
        ·
          by_cases hs439 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ)
          ·
            have hq0 : 0 ≤ (25 / 2 : ℝ) * a + (-21 / 2 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10315 / 1292 : ℝ) * a + (-25 / 17 : ℝ) * b + (1250 / 323 : ℝ) * m + (44843 / 6460 : ℝ) := by linarith
            have hq2 : 0 ≤ (-145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (283 / 40 : ℝ) := by linarith
            have hq3 : 0 ≤ (11825 / 7752 : ℝ) * a + (575 / 102 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6503 / 2584 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs441 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
              have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs443 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
              ·
                by_cases hs444 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs446 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs448 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs450 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                      ·
                        by_cases hs451 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                          have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs453 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                          ·
                            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs455 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                            ·
                              by_cases hs456 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs458 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs460 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs462 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                              exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs466 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                        ·
                          by_cases hs467 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                            have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs469 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs471 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs473 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs475 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs478 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                          ·
                            by_cases hs479 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs481 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs483 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs485 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                            exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs489 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                ·
                  by_cases hs490 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs492 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs494 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs496 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                        ·
                          have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs498 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                          ·
                            by_cases hs499 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs501 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                              ·
                                by_cases hs502 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs504 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs506 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs510 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                            ·
                              by_cases hs511 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs513 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs515 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs518 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs520 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs523 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs525 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs527 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs529 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs531 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs533 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs535 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs538 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
          ·
            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
            have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs540 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
              have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
              have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs542 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
              ·
                by_cases hs543 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs545 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs547 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                    ·
                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs549 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs551 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                        ·
                          by_cases hs552 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs554 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs556 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs559 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs561 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs563 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs566 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                  have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs568 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs570 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                      have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs572 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs574 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs576 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                            have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs579 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ)
        ·
          by_cases hs580 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ)
          ·
            by_cases hs581 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (759 / 50 : ℝ) * a + (10 : ℝ) * b + (-10 : ℝ) * m + (-759 / 50 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5233 / 350 : ℝ) * a + (-10 : ℝ) * b + (120 / 7 : ℝ) * m + (4633 / 350 : ℝ) := by linarith
              have hq3 : 0 ≤ (859 / 70 : ℝ) * a + (-50 / 7 : ℝ) * m + (-669 / 70 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs583 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
              ·
                by_cases hs584 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                  have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                  have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs586 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs588 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs590 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs592 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs594 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs596 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                              have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs599 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                ·
                  have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                  have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                  have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs601 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs603 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                      have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs605 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                        have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                        have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs608 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
            ·
              by_cases hs609 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
                have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
                have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs611 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
                ·
                  by_cases hs612 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                    have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                    have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs614 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                      have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs616 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                        have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs618 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                          have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                  have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                  have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                  exact tetra14 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs622 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs624 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                  have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs626 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs628 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                      have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs630 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                        have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs632 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs634 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                            have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                            have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs636 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                            ·
                              have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs638 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ)
                              ·
                                have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs640 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-32575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (32575 / 6732 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (127175 / 20196 : ℝ) * a + (21275 / 5049 : ℝ) * b + (-625 / 5049 : ℝ) * m + (-147371 / 20196 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (13775 / 10098 : ℝ) * a + (-14150 / 5049 : ℝ) * b + (-18125 / 5049 : ℝ) * m + (6421 / 10098 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-4750 / 1683 : ℝ) * a + (-4750 / 1683 : ℝ) * b + (12500 / 1683 : ℝ) * m + (4750 / 1683 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (14725 / 10098 : ℝ) * a + (28400 / 5049 : ℝ) * b + (-19375 / 5049 : ℝ) * m + (-24823 / 10098 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (51575 / 6732 : ℝ) * a + (2375 / 1683 : ℝ) * b + (-6250 / 1683 : ℝ) * m + (-44843 / 6732 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-127175 / 20196 : ℝ) * a + (-21275 / 5049 : ℝ) * b + (625 / 5049 : ℝ) * m + (147371 / 20196 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs643 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ)
          ·
            by_cases hs644 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ)
            ·
              have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
              have hq1 : 0 ≤ (155 / 24 : ℝ) * a + (25 / 6 : ℝ) * b + (-179 / 24 : ℝ) := by linarith
              have hq2 : 0 ≤ (805 / 4464 : ℝ) * a + (-9025 / 1116 : ℝ) * b + (625 / 93 : ℝ) * m + (5123 / 4464 : ℝ) := by linarith
              have hq3 : 0 ≤ (26165 / 4464 : ℝ) * a + (4375 / 1116 : ℝ) * b + (-625 / 93 : ℝ) * m + (-23165 / 4464 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs646 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs648 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                  have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs650 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ)
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs652 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ)
                    ·
                      by_cases hs653 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ)
                      ·
                        by_cases hs654 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                          have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (-849 / 116 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-2575 / 9367 : ℝ) * b + (1250 / 323 : ℝ) * m + (184019 / 37468 : ℝ) := by linarith
                          have hq3 : 0 ≤ (42950 / 9367 : ℝ) * b + (-1250 / 323 : ℝ) * m + (-6841 / 9367 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs656 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-250 / 29 : ℝ) * b + (120 / 29 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-25 / 13 : ℝ) * a + (28300 / 7163 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6421 / 7163 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (125 / 29 : ℝ) * b + (485 / 116 : ℝ) := by linarith
                            have hq3 : 0 ≤ (425 / 52 : ℝ) * a + (2575 / 7163 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-184019 / 28652 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs658 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                              have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (-22789 / 3436 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (10 : ℝ) * b + (-4125 / 859 : ℝ) * m + (56261 / 17180 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-10 : ℝ) * b + (7250 / 859 : ℝ) * m + (6841 / 4295 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs660 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-6250 / 859 : ℝ) * m + (2375 / 859 : ℝ) := by linarith
                                have hq1 : 0 ≤ (10 : ℝ) * b + (-1000 / 859 : ℝ) * m + (-14421 / 4295 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (3125 / 859 : ℝ) * m + (16725 / 3436 : ℝ) := by linarith
                                have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-10 : ℝ) * b + (4125 / 859 : ℝ) * m + (-56261 / 17180 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs662 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (-21 / 4 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (7025 / 1771 : ℝ) * b + (5625 / 1771 : ℝ) * m + (99 / 28 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-42950 / 5313 : ℝ) * b + (5000 / 5313 : ℝ) * m + (19 / 7 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                        have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs667 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ)
            ·
              by_cases hs668 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ)
              ·
                have hq0 : 0 ≤ (-25 / 2 : ℝ) * a + (25 / 2 : ℝ) := by linarith
                have hq1 : 0 ≤ (6515 / 988 : ℝ) * a + (-25 / 13 : ℝ) * b + (1250 / 247 : ℝ) * m + (-6515 / 988 : ℝ) := by linarith
                have hq2 : 0 ≤ (145 / 24 : ℝ) * a + (-25 / 6 : ℝ) * b + (-97 / 24 : ℝ) := by linarith
                have hq3 : 0 ≤ (-805 / 5928 : ℝ) * a + (475 / 78 : ℝ) * b + (-1250 / 247 : ℝ) * m + (-5123 / 5928 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs670 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
                ·
                  by_cases hs671 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                    have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (6250 / 759 : ℝ) * b + (-6250 / 759 : ℝ) * m + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-800 / 5313 : ℝ) * b + (38750 / 5313 : ℝ) * m + (-12 / 7 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-3125 / 759 : ℝ) * b + (3125 / 759 : ℝ) * m + (25 / 4 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 4 : ℝ) * a + (-7025 / 1771 : ℝ) * b + (-5625 / 1771 : ℝ) * m + (-99 / 28 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs675 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (-531 / 124 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-16775 / 4061 : ℝ) * b + (625 / 131 : ℝ) * m + (99029 / 16244 : ℝ) := by linarith
                have hq3 : 0 ≤ (400 / 4061 : ℝ) * b + (-625 / 131 : ℝ) * m + (4554 / 4061 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (250 / 31 : ℝ) * b + (-60 / 31 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 186 : ℝ) * a + (-28400 / 2883 : ℝ) * b + (625 / 93 : ℝ) * m + (24823 / 5766 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 4 : ℝ) * a + (-125 / 31 : ℝ) * b + (895 / 124 : ℝ) := by linarith
                have hq3 : 0 ≤ (3275 / 372 : ℝ) * a + (16775 / 2883 : ℝ) * b + (-625 / 93 : ℝ) * m + (-99029 / 11532 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell5
