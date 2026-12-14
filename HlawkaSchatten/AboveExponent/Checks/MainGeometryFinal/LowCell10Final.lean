module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
noncomputable def vertices : Fin 10 → Fin 3 → ℝ := ![![(3 / 5 : ℝ), (6 / 25 : ℝ), (4 / 25 : ℝ)], ![(3 / 5 : ℝ), (6 / 25 : ℝ), (23 / 50 : ℝ)], ![(3 / 5 : ℝ), (2 / 5 : ℝ), (0 : ℝ)], ![(3 / 5 : ℝ), (43 / 100 : ℝ), (57 / 5000 : ℝ)], ![(3 / 5 : ℝ), (43 / 100 : ℝ), (23 / 50 : ℝ)], ![(19 / 25 : ℝ), (6 / 25 : ℝ), (0 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (57 / 625 : ℝ)], ![(1 : ℝ), (6 / 25 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (43 / 100 : ℝ), (817 / 5000 : ℝ)], ![(1 : ℝ), (43 / 100 : ℝ), (23 / 50 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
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
private theorem tetra1 (a b m : ℝ)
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
private theorem tetra2 (a b m : ℝ)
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
private theorem tetra3 (a b m : ℝ)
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
private theorem tetra4 (a b m : ℝ)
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
private theorem tetra5 (a b m : ℝ)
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
private theorem tetra6 (a b m : ℝ)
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
private theorem tetra7 (a b m : ℝ)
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
private theorem tetra8 (a b m : ℝ)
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
private theorem tetra9 (a b m : ℝ)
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
private theorem tetra10 (a b m : ℝ)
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
private theorem tetra11 (a b m : ℝ)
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
private theorem tetra12 (a b m : ℝ)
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
private theorem tetra13 (a b m : ℝ)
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
private theorem tetra14 (a b m : ℝ)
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
private theorem tetra15 (a b m : ℝ)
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

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (3 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (6 / 25 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-43 / 100 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ)
      ·
        have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
        have hq1 : 0 ≤ (-575 / 209 : ℝ) * a + (100 / 19 : ℝ) * b + (81 / 209 : ℝ) := by linarith
        have hq2 : 0 ≤ (2491 / 1672 : ℝ) * a + (-100 / 19 : ℝ) * b + (10 / 3 : ℝ) * m + (-823 / 5016 : ℝ) := by linarith
        have hq3 : 0 ≤ (-389 / 88 : ℝ) * a + (-10 / 3 : ℝ) * m + (1105 / 264 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)
        ·
          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
          exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
            ·
              have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
              have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
              have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                  have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
                  have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs13 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                    have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                    have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                    have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs15 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs17 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                      ·
                        by_cases hs18 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs20 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs22 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs25 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                        ·
                          by_cases hs26 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                            have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs28 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs31 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs35 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
            ·
              by_cases hs36 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
                have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
                have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs38 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                  have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                  have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                  have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs40 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                  ·
                    by_cases hs41 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs43 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                        have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs45 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs47 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs50 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                      have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs52 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs54 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs57 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs59 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                ·
                  by_cases hs60 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs62 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                      have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs64 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs66 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs69 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                  ·
                    by_cases hs70 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                      have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs72 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs74 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs77 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                      have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs79 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                        have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs82 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)
      ·
        by_cases hs83 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)
        ·
          have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
          have hq1 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ) := by linarith
          have hq2 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ) := by linarith
          have hq3 : 0 ≤ (-37365 / 34496 : ℝ) * a + (375 / 98 : ℝ) * b + (-475 / 196 : ℝ) * m + (4115 / 34496 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs85 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
          ·
            by_cases hs86 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
            ·
              have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
              have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
              have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs89 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
            ·
              by_cases hs90 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
                have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
                have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs92 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
                ·
                  by_cases hs93 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                    have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                    have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                    have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs95 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs97 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs99 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                          have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs101 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                            have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs104 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs106 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                      have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs108 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs110 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                        ·
                          by_cases hs111 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs113 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                              have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                              have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                              have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                              exact tetra15 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                          have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                          have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                          exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
              have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
              have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
              have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
              exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs118 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
          have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
          have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
          have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs120 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
          ·
            by_cases hs121 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
              have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
              have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs123 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs125 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
                ·
                  by_cases hs126 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs128 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                      have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs130 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs132 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs134 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                            have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs136 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                            ·
                              by_cases hs137 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs139 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs141 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs143 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs145 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                              have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                              have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs149 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs151 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                      have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs153 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                      ·
                        by_cases hs154 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs156 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                            have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs158 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                            ·
                              by_cases hs159 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs161 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs163 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs165 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs167 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs170 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                              ·
                                by_cases hs171 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs173 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs175 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs177 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs180 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs182 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs184 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs187 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs189 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs191 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs193 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                              ·
                                have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs195 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs197 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs200 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
              have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
              have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs202 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ)
              ·
                by_cases hs203 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs205 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs207 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                      have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs209 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                        have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                        have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                        exact tetra14 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs211 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                          have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs213 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs215 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs217 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                              ·
                                have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs220 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs222 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs224 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                      exact tetra14 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs226 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs228 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs230 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs232 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                            ·
                              have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                              have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs234 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs236 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs239 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ)
    ·
      by_cases hs240 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ)
      ·
        by_cases hs241 : 0 ≤ (-37365 / 34496 : ℝ) * a + (375 / 98 : ℝ) * b + (-475 / 196 : ℝ) * m + (4115 / 34496 : ℝ)
        ·
          have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
          have hq1 : 0 ≤ (-3965 / 2156 : ℝ) * a + (100 / 49 : ℝ) * b + (100 / 49 : ℝ) * m + (619 / 2156 : ℝ) := by linarith
          have hq2 : 0 ≤ (-95195 / 34496 : ℝ) * a + (-575 / 98 : ℝ) * b + (75 / 196 : ℝ) * m + (138077 / 34496 : ℝ) := by linarith
          have hq3 : 0 ≤ (-37365 / 34496 : ℝ) * a + (375 / 98 : ℝ) * b + (-475 / 196 : ℝ) * m + (4115 / 34496 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs243 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
          ·
            by_cases hs244 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ)
            ·
              have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
              have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
              have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
              have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs246 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs248 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
                ·
                  by_cases hs249 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                    have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                    have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                    have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs251 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs253 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                        have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs255 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                          have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs257 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                          ·
                            by_cases hs258 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs260 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs262 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs265 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs267 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs271 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
            ·
              by_cases hs272 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
                have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
                have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs274 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
                ·
                  by_cases hs275 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                    have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                    have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                    have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs277 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs279 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                        have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs281 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                        ·
                          by_cases hs282 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ)
                          ·
                            have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                            have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs284 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs286 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs288 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs291 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs293 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs295 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                  exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs299 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs301 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs303 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs305 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                      have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs307 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                        have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs309 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs311 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs314 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
        ·
          by_cases hs315 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
          ·
            have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
            have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
            have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs317 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
              have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
              have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs319 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
              ·
                by_cases hs320 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                  have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                  have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                  have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs322 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs324 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                    ·
                      by_cases hs325 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                        have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs327 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                          have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs329 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs331 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs333 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs336 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                      ·
                        have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                        have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs338 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                          have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs340 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs342 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                exact tetra10 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs346 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
          ·
            by_cases hs347 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
              have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
              have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs349 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
              ·
                by_cases hs350 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                  have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                  have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                  have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs352 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs354 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs356 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                      ·
                        by_cases hs357 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ)
                        ·
                          have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                          have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs359 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                          ·
                            by_cases hs360 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                              have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs362 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs364 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs368 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                        ·
                          by_cases hs369 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                            have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                            have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs371 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs373 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs377 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs379 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs381 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                      exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs383 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                        have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs386 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
              have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
              have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs388 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs390 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs392 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs394 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                      have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs397 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ)
      ·
        by_cases hs398 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ)
        ·
          by_cases hs399 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ)
          ·
            have hq0 : 0 ≤ (125 / 22 : ℝ) * a + (-75 / 22 : ℝ) := by linarith
            have hq1 : 0 ≤ (-157775 / 49346 : ℝ) * a + (-1900 / 2243 : ℝ) * b + (5000 / 2243 : ℝ) * m + (111385 / 49346 : ℝ) := by linarith
            have hq2 : 0 ≤ (-1225 / 66 : ℝ) * a + (-100 / 3 : ℝ) * b + (1681 / 66 : ℝ) := by linarith
            have hq3 : 0 ≤ (2379875 / 148038 : ℝ) * a + (230000 / 6729 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-3451925 / 148038 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs401 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
              have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
              have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs403 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
              ·
                by_cases hs404 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
                ·
                  have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                  have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                  have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                  have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs406 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
                  ·
                    by_cases hs407 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                    ·
                      have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                      have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                      have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs411 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs413 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                    have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                    have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                    exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs416 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
          ·
            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
            have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
            exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs418 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
              have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
              have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs420 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs423 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ)
        ·
          by_cases hs424 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ)
          ·
            by_cases hs425 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (575 / 266 : ℝ) * a + (100 / 19 : ℝ) * b + (-911 / 266 : ℝ) := by linarith
              have hq2 : 0 ≤ (-512725 / 981008 : ℝ) * a + (-100 / 19 : ℝ) * b + (1250 / 461 : ℝ) * m + (1509301 / 981008 : ℝ) := by linarith
              have hq3 : 0 ≤ (145875 / 51632 : ℝ) * a + (-1250 / 461 : ℝ) * m + (-81475 / 51632 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
              have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
              have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
              exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs428 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
            ·
              by_cases hs429 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ)
              ·
                have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
                have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
                have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
                have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                exact tetra9 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs432 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
              ·
                have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs434 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
                ·
                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                  have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                  have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs436 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs438 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                      have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs440 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs442 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                        ·
                          by_cases hs443 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ)
                          ·
                            by_cases hs444 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs446 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs448 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs450 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs452 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs455 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                            ·
                              by_cases hs456 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                                have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs458 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs460 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs462 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (31555 / 9278 : ℝ) * a + (4180 / 4639 : ℝ) * b + (-11000 / 4639 : ℝ) * m + (-22277 / 9278 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (93100 / 13917 : ℝ) * a + (-123600 / 4639 : ℝ) * b + (-245000 / 13917 : ℝ) * m + (35459 / 4639 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-223865 / 27834 : ℝ) * a + (128920 / 4639 : ℝ) * b + (203000 / 13917 : ℝ) * m + (-58363 / 9278 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs465 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                              ·
                                have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                                have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs467 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs470 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                            have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                            have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs472 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                            ·
                              have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                              have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs474 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs477 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ)
          ·
            by_cases hs478 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ)
            ·
              have hq0 : 0 ≤ (-125 / 28 : ℝ) * a + (125 / 28 : ℝ) := by linarith
              have hq1 : 0 ≤ (62775 / 41524 : ℝ) * a + (-1900 / 1483 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-62775 / 41524 : ℝ) := by linarith
              have hq2 : 0 ≤ (175 / 76 : ℝ) * a + (-100 / 19 : ℝ) * b + (-3 / 76 : ℝ) := by linarith
              have hq3 : 0 ≤ (512725 / 788956 : ℝ) * a + (184400 / 28177 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1509301 / 788956 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs480 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
              ·
                by_cases hs481 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                  have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs484 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                  have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs487 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ)
            ·
              have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
              have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (-110 / 23 : ℝ) * b + (-81 / 230 : ℝ) := by linarith
              have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (109 / 46 : ℝ) * b + (10 / 3 : ℝ) * m + (1373 / 3450 : ℝ) := by linarith
              have hq3 : 0 ≤ (-389 / 46 : ℝ) * b + (-10 / 3 : ℝ) * m + (6146 / 1725 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs489 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ)
              ·
                by_cases hs490 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ)
                ·
                  have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10 / 7 : ℝ) * a + (-1213 / 322 : ℝ) * b + (10 / 7 : ℝ) * m + (-731 / 4025 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-115 / 28 : ℝ) * a + (-2939 / 644 : ℝ) * b + (15 / 7 : ℝ) * m + (67889 / 16100 : ℝ) := by linarith
                  have hq3 : 0 ≤ (75 / 28 : ℝ) * a + (-1635 / 644 : ℝ) * b + (-25 / 7 : ℝ) * m + (-1373 / 3220 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs492 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                  ·
                    have hq0 : 0 ≤ (250 / 23 : ℝ) * b + (-60 / 23 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 6 : ℝ) * a + (-700 / 69 : ℝ) * b + (911 / 138 : ℝ) := by linarith
                    have hq3 : 0 ≤ (14375 / 2766 : ℝ) * a + (367375 / 63618 : ℝ) * b + (-1250 / 461 : ℝ) * m + (-339445 / 63618 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                    have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                    have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs495 : 0 ≤ (-475 / 461 : ℝ) * a + (-137825 / 21206 : ℝ) * b + (1250 / 461 : ℝ) * m + (24842 / 10603 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                  have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                  exact tetra12 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs497 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ)
                  ·
                    by_cases hs498 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (220 / 49 : ℝ) * b + (-1681 / 490 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (44540 / 109907 : ℝ) * b + (5000 / 2243 : ℝ) * m + (1429153 / 1099070 : ℝ) := by linarith
                      have hq3 : 0 ≤ (583500 / 109907 : ℝ) * b + (-5000 / 2243 : ℝ) * m + (-138205 / 109907 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs500 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                        have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs502 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs504 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                            have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs506 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                            ·
                              have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                              have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs508 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                                have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                                have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                                have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                                exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs511 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-500 / 49 : ℝ) * b + (215 / 49 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-1900 / 1483 : ℝ) * a + (370800 / 72667 : ℝ) * b + (5000 / 1483 : ℝ) * m + (-106377 / 72667 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (40 / 7 : ℝ) * b + (3 / 70 : ℝ) := by linarith
                      have hq3 : 0 ≤ (11215 / 2966 : ℝ) * a + (-44540 / 72667 : ℝ) * b + (-5000 / 1483 : ℝ) * m + (-1429153 / 726670 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs513 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5 / 2 : ℝ) * a + (2200 / 1167 : ℝ) * m + (-5525 / 2334 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (100 / 19 : ℝ) * b + (1400 / 7391 : ℝ) * m + (2213 / 14782 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-100 / 19 : ℝ) * b + (49000 / 22173 : ℝ) * m + (27641 / 22173 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs515 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-5000 / 1167 : ℝ) * m + (2300 / 1167 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 19 : ℝ) * b + (46000 / 22173 : ℝ) * m + (-49168 / 22173 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-5 / 2 : ℝ) * a + (2800 / 1167 : ℝ) * m + (3259 / 2334 : ℝ) := by linarith
                          have hq3 : 0 ≤ (5 / 2 : ℝ) * a + (-100 / 19 : ℝ) * b + (-1400 / 7391 : ℝ) * m + (-2213 / 14782 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs517 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ)
                          ·
                            have hq0 : 0 ≤ (5000 / 1673 : ℝ) * a + (5000 / 1673 : ℝ) * b + (5000 / 1673 : ℝ) * m + (-5000 / 1673 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-28325 / 6692 : ℝ) * a + (-28325 / 6692 : ℝ) * b + (3375 / 1673 : ℝ) * m + (28325 / 6692 : ℝ) := by linarith
                            have hq2 : 0 ≤ (19825 / 6692 : ℝ) * a + (-5500 / 1673 : ℝ) * b + (-5500 / 1673 : ℝ) * m + (-3095 / 6692 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-2875 / 1673 : ℝ) * a + (30325 / 6692 : ℝ) * b + (-2875 / 1673 : ℝ) * m + (731 / 3346 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs519 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                              have hq1 : 0 ≤ (4600 / 4639 : ℝ) * a + (551300 / 88141 : ℝ) * b + (-230000 / 88141 : ℝ) * m + (-198736 / 88141 : ℝ) := by linarith
                              have hq2 : 0 ≤ (30725 / 9278 : ℝ) * a + (-1617800 / 264423 : ℝ) * b + (595000 / 264423 : ℝ) * m + (-184821 / 176282 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-20925 / 9278 : ℝ) * a + (26600 / 13917 : ℝ) * b + (-70000 / 13917 : ℝ) * m + (20925 / 9278 : ℝ) := by linarith
                              exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-9500 / 4639 : ℝ) * a + (-9500 / 4639 : ℝ) * b + (25000 / 4639 : ℝ) * m + (9500 / 4639 : ℝ) := by linarith
                              have hq1 : 0 ≤ (566500 / 199477 : ℝ) * a + (566500 / 199477 : ℝ) * b + (-270000 / 199477 : ℝ) * m + (-566500 / 199477 : ℝ) := by linarith
                              have hq2 : 0 ≤ (1119325 / 797908 : ℝ) * a + (-966900 / 199477 : ℝ) * b + (-507500 / 199477 : ℝ) * m + (875445 / 797908 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1751325 / 797908 : ℝ) * a + (808900 / 199477 : ℝ) * b + (-297500 / 199477 : ℝ) * m + (554463 / 797908 : ℝ) := by linarith
                              exact tetra14 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell10
