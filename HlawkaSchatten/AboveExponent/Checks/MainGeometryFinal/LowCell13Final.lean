module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13
noncomputable def vertices : Fin 8 → Fin 3 → ℝ := ![![(7 / 50 : ℝ), (7 / 50 : ℝ), (18 / 25 : ℝ)], ![(27 / 100 : ℝ), (27 / 100 : ℝ), (23 / 50 : ℝ)], ![(7 / 25 : ℝ), (0 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (0 : ℝ), (3 / 5 : ℝ)], ![(2 / 5 : ℝ), (57 / 1250 : ℝ), (18 / 25 : ℝ)], ![(2 / 5 : ℝ), (7 / 50 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (23 / 50 : ℝ)], ![(2 / 5 : ℝ), (2 / 5 : ℝ), (18 / 25 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ))
    (hq1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ))
    (hq2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ))
    (hq3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (650 / 51 : ℝ) * a + (-25 / 3 : ℝ) * m + (46 / 51 : ℝ), (-193750 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-50000 / 22593 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (127300 / 22593 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-36385 / 22593 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ))
    (hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ))
    (hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ))
    (hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (223 / 51 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-5162 / 1785 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (1262 / 663 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (58832 / 23205 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (2339 / 663 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-8503 / 3315 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ))
    (hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ))
    (hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ))
    (hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (-100 / 51 : ℝ) * a + (40 / 51 : ℝ), (198 / 17 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3448 / 1105 : ℝ), (-5822 / 663 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (15724 / 3315 : ℝ), (4600 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3013 / 663 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ))
    (hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ))
    (hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ))
    (hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (-100 / 13 : ℝ) * a + (-1900 / 767 : ℝ) * m + (3234 / 767 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ), (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-2586 / 767 : ℝ) * m + (29739 / 19175 : ℝ), (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (1236 / 767 : ℝ) * m + (-54039 / 19175 : ℝ), (50 / 59 : ℝ) * m + (-23 / 59 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ))
    (hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ))
    (hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ))
    (hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-5333 / 4095 : ℝ) * m + (28166 / 11375 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1268 / 315 : ℝ) * m + (-2536 / 875 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (1657 / 585 : ℝ) * m + (-4189 / 1625 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ))
    (hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ))
    (hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ))
    (hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-25 / 3 : ℝ) * a + (65 / 18 : ℝ) * m + (11 / 15 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (-3125 / 3987 : ℝ) * m + (-2750 / 1329 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-10 / 9 : ℝ) * m + (4 / 5 : ℝ), (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (21755 / 7974 : ℝ) * m + (-3686 / 2215 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ))
    (hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ))
    (hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-34200 / 10517 : ℝ) * a + (-6250 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ), (-20000 / 10517 : ℝ) * a + (20000 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (13575 / 10517 : ℝ) * a + (26875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ))
    (hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ))
    (hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (-8050 / 809 : ℝ) * a + (23750 / 10517 : ℝ) * b + (40 / 13 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (625 / 809 : ℝ) * a + (-625 / 809 : ℝ) * b + (0 : ℝ), (92775 / 10517 : ℝ) * a + (-11875 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ), (-28750 / 10517 : ℝ) * a + (28750 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ))
    (hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ))
    (hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-78475 / 8274 : ℝ) * a + (-19375 / 8274 : ℝ) * b + (-78475 / 8274 : ℝ) * m + (78475 / 8274 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (45800 / 4137 : ℝ) * a + (16250 / 4137 : ℝ) * b + (80275 / 4137 : ℝ) * m + (-66485 / 4137 : ℝ), (-8125 / 1182 : ℝ) * a + (-8125 / 1182 : ℝ) * b + (-17975 / 1182 : ℝ) * m + (15217 / 1182 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ))
    (hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ))
    (hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-74725 / 15366 : ℝ) * a + (-15625 / 15366 : ℝ) * b + (-15625 / 15366 : ℝ) * m + (39265 / 15366 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (25975 / 8274 : ℝ) * a + (-33125 / 8274 : ℝ) * b + (25975 / 8274 : ℝ) * m + (-17701 / 8274 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (-191675 / 53781 : ℝ) * a + (-14375 / 53781 : ℝ) * b + (-398525 / 53781 : ℝ) * m + (315785 / 53781 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ))
    (hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ))
    (hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-28750 / 7683 : ℝ) * a + (-28750 / 7683 : ℝ) * b + (800 / 7683 : ℝ) * m + (15157 / 7683 : ℝ), (-700 / 591 : ℝ) * a + (50000 / 7683 : ℝ) * b + (-700 / 591 : ℝ) * m + (826 / 7683 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (-925 / 2561 : ℝ) * a + (-20625 / 2561 : ℝ) * b + (-10775 / 2561 : ℝ) * m + (10775 / 2561 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ), (625 / 591 : ℝ) * a + (625 / 591 : ℝ) * b + (625 / 591 : ℝ) * m + (-625 / 591 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ))
    (hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ))
    (hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ))
    (hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-19700 / 2611 : ℝ) * a + (-16250 / 7833 : ℝ) * b + (6175 / 7833 : ℝ) * m + (6645 / 2611 : ℝ), (12350 / 7833 : ℝ) * a + (-32500 / 7833 : ℝ) * b + (-52925 / 7833 : ℝ) * m + (34648 / 7833 : ℝ), (18750 / 2611 : ℝ) * a + (23750 / 7833 : ℝ) * b + (18750 / 2611 : ℝ) * m + (-18750 / 2611 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ), (-1900 / 7833 : ℝ) * a + (5000 / 7833 : ℝ) * b + (-1900 / 7833 : ℝ) * m + (1900 / 7833 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (0 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-2 / 5 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ)
      ·
        have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
        have hq1 : 0 ≤ (57200 / 7531 : ℝ) * a + (1250 / 443 : ℝ) * b + (-475 / 443 : ℝ) * m + (-18035 / 7531 : ℝ) := by linarith
        have hq2 : 0 ≤ (-149450 / 22593 : ℝ) * a + (-1250 / 443 : ℝ) * b + (12500 / 1329 : ℝ) * m + (-67720 / 22593 : ℝ) := by linarith
        have hq3 : 0 ≤ (250 / 17 : ℝ) * a + (-25 / 3 : ℝ) * m + (2 / 17 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
        ·
          by_cases hs6 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
            have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by linarith
            have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by linarith
            have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by linarith
            exact tetra1 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs8 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
              have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
              have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
              exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs12 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs15 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
          ·
            by_cases hs16 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs18 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs20 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
          ·
            have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
            have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
            have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
            have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
            exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs24 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ)
      ·
        by_cases hs25 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
          have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by linarith
          have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by linarith
          have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs27 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
          ·
            by_cases hs28 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs30 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                by_cases hs31 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
                ·
                  have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
                  have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
                  have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
                  exact tetra3 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs33 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                  ·
                    by_cases hs34 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                      have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                      have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                      exact tetra4 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs36 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs38 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                          have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs42 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                ·
                  by_cases hs43 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs45 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs47 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                        have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs51 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs53 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                by_cases hs54 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs56 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs58 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs61 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  by_cases hs62 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs64 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs68 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
        ·
          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
          exact tetra9 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs70 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
          ·
            by_cases hs71 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs73 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs75 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  by_cases hs76 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs78 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs81 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs84 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs86 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs88 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs90 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs92 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs94 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs97 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ)
    ·
      by_cases hs98 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ)
      ·
        by_cases hs99 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ)
        ·
          have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
          have hq1 : 0 ≤ (1213 / 221 : ℝ) * a + (25 / 13 : ℝ) * b + (25 / 13 : ℝ) * m + (-3701 / 1105 : ℝ) := by linarith
          have hq2 : 0 ≤ (19 / 3 : ℝ) * a + (-25 / 7 : ℝ) * b + (25 / 7 : ℝ) * m + (-386 / 105 : ℝ) := by linarith
          have hq3 : 0 ≤ (854 / 221 : ℝ) * a + (150 / 91 : ℝ) * b + (-500 / 91 : ℝ) * m + (13544 / 7735 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs101 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
          ·
            by_cases hs102 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ)
            ·
              have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
              have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
              have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
              have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs104 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs106 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
                ·
                  by_cases hs107 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                    have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs109 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                      have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                      have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                  have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs113 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
            ·
              by_cases hs114 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs116 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs119 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs122 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
        ·
          by_cases hs123 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
            have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
            have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
            have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs125 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ)
            ·
              by_cases hs126 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
              ·
                have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
                have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
                have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs128 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs131 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs134 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs136 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
              have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
              have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
              have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
              exact tetra6 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs139 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ)
      ·
        by_cases hs140 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ)
        ·
          by_cases hs141 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ)
          ·
            have hq0 : 0 ≤ (-800 / 51 : ℝ) * a + (320 / 51 : ℝ) := by linarith
            have hq1 : 0 ≤ (5900 / 663 : ℝ) * a + (50 / 13 : ℝ) * m + (-3533 / 663 : ℝ) := by linarith
            have hq2 : 0 ≤ (694 / 51 : ℝ) * a + (-50 / 13 : ℝ) * b + (-12944 / 3315 : ℝ) := by linarith
            have hq3 : 0 ≤ (-266 / 39 : ℝ) * a + (50 / 13 : ℝ) * b + (-50 / 13 : ℝ) * m + (772 / 195 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs143 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
            ·
              have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
              have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
              have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs145 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
              ·
                by_cases hs146 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                  have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs148 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                    have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                    have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs151 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
                ·
                  have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                  have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs153 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs155 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                      have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs157 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                      ·
                        by_cases hs158 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by linarith
                          have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
                          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                        have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                        exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs162 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
            have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
            have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
            have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
            exact tetra4 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs164 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
            ·
              have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
              have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
              have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
              have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs166 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs169 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ)
        ·
          by_cases hs170 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ)
          ·
            have hq0 : 0 ≤ (400 / 59 : ℝ) * m + (-184 / 59 : ℝ) := by linarith
            have hq1 : 0 ≤ (50 / 13 : ℝ) * a + (50 / 13 : ℝ) * b + (586 / 767 : ℝ) * m + (-46564 / 19175 : ℝ) := by linarith
            have hq2 : 0 ≤ (-100 / 13 : ℝ) * a + (-2550 / 767 : ℝ) * m + (3533 / 767 : ℝ) := by linarith
            have hq3 : 0 ≤ (50 / 13 : ℝ) * a + (-50 / 13 : ℝ) * b + (-3236 / 767 : ℝ) * m + (37214 / 19175 : ℝ) := by linarith
            exact tetra3 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs172 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
            ·
              by_cases hs173 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs176 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs178 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs181 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ)
          ·
            by_cases hs182 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ)
            ·
              by_cases hs183 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (25 / 13 : ℝ) * a + (25 / 13 : ℝ) * b + (769 / 195 : ℝ) * m + (-5489 / 1625 : ℝ) := by linarith
                have hq2 : 0 ≤ (-500 / 91 : ℝ) * a + (150 / 91 : ℝ) * b + (-87 / 455 : ℝ) * m + (19066 / 11375 : ℝ) := by linarith
                have hq3 : 0 ≤ (25 / 7 : ℝ) * a + (-25 / 7 : ℝ) * b + (1618 / 315 : ℝ) * m + (-3236 / 875 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs186 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs189 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ)
            ·
              by_cases hs190 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ)
              ·
                have hq0 : 0 ≤ (-80 / 9 : ℝ) * m + (32 / 5 : ℝ) := by linarith
                have hq1 : 0 ≤ (-475 / 443 : ℝ) * a + (1250 / 443 : ℝ) * b + (10205 / 2658 : ℝ) * m + (-5458 / 2215 : ℝ) := by linarith
                have hq2 : 0 ≤ (-25 / 3 : ℝ) * a + (85 / 18 : ℝ) * m + (-1 / 15 : ℝ) := by linarith
                have hq3 : 0 ≤ (12500 / 1329 : ℝ) * a + (-1250 / 443 : ℝ) * b + (145 / 443 : ℝ) * m + (-19066 / 6645 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs192 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
                ·
                  have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                  have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs194 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs196 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs198 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs201 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ)
              ·
                have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                have hq1 : 0 ≤ (5450 / 10517 : ℝ) * a + (35000 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (-25 / 13 : ℝ) := by linarith
                have hq2 : 0 ≤ (-42325 / 10517 : ℝ) * a + (1875 / 10517 : ℝ) * b + (25 / 13 : ℝ) * m + (2 / 13 : ℝ) := by linarith
                have hq3 : 0 ≤ (-28125 / 10517 : ℝ) * a + (28125 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (36 / 13 : ℝ) := by linarith
                exact tetra6 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs203 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ)
                ·
                  by_cases hs204 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ)
                  ·
                    have hq0 : 0 ≤ (5000 / 809 : ℝ) * a + (-5000 / 809 : ℝ) * b + (0 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-36875 / 10517 : ℝ) * a + (36875 / 10517 : ℝ) * b + (50 / 13 : ℝ) * m + (-23 / 13 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-8675 / 809 : ℝ) * a + (31875 / 10517 : ℝ) * b + (40 / 13 : ℝ) := by linarith
                    have hq3 : 0 ≤ (84650 / 10517 : ℝ) * a + (-3750 / 10517 : ℝ) * b + (-50 / 13 : ℝ) * m + (-4 / 13 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs206 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                    ·
                      by_cases hs207 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by linarith
                        have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs209 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
                          have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by linarith
                          exact tetra10 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                      have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                      exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs213 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ)
                  ·
                    by_cases hs214 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ)
                    ·
                      have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-29075 / 2758 : ℝ) * a + (-9375 / 2758 : ℝ) * b + (-29075 / 2758 : ℝ) * m + (29075 / 2758 : ℝ) := by linarith
                      have hq2 : 0 ≤ (41425 / 4137 : ℝ) * a + (11875 / 4137 : ℝ) * b + (25300 / 1379 : ℝ) * m + (-62110 / 4137 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-3125 / 394 : ℝ) * a + (-3125 / 394 : ℝ) * b + (-19225 / 1182 : ℝ) * m + (5489 / 394 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs216 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ)
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-30325 / 5122 : ℝ) * a + (-10625 / 5122 : ℝ) * b + (-10625 / 5122 : ℝ) * m + (18505 / 5122 : ℝ) := by linarith
                        have hq2 : 0 ≤ (17225 / 8274 : ℝ) * a + (-41875 / 8274 : ℝ) * b + (17225 / 8274 : ℝ) * m + (-8951 / 8274 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-82850 / 17927 : ℝ) * a + (-23750 / 17927 : ℝ) * b + (-151800 / 17927 : ℝ) * m + (124220 / 17927 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ) := by linarith
                        exact tetra10 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-15200 / 7833 : ℝ) * a + (40000 / 7833 : ℝ) * b + (-15200 / 7833 : ℝ) * m + (15200 / 7833 : ℝ) := by linarith
                    have hq1 : 0 ≤ (58150 / 7833 : ℝ) * a + (6250 / 2611 : ℝ) * b + (58150 / 7833 : ℝ) * m + (-58150 / 7833 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-57200 / 7833 : ℝ) * a + (-21250 / 7833 : ℝ) * b + (8075 / 7833 : ℝ) * m + (18035 / 7833 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4750 / 2611 : ℝ) * a + (-12500 / 2611 : ℝ) * b + (-51025 / 7833 : ℝ) * m + (10916 / 2611 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13
