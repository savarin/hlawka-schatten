module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-! Exact constructive coverage of the original closed MAIN cell. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
noncomputable def vertices : Fin 10 → Fin 3 → ℝ := ![![(13 / 20 : ℝ), (23 / 100 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (23 / 100 : ℝ), (363 / 380 : ℝ)], ![(13 / 20 : ℝ), (247 / 1000 : ℝ), (1 : ℝ)], ![(13 / 20 : ℝ), (13 / 25 : ℝ), (23 / 50 : ℝ)], ![(13 / 20 : ℝ), (13 / 25 : ℝ), (1 : ℝ)], ![(1 : ℝ), (23 / 100 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (23 / 100 : ℝ), (23 / 38 : ℝ)], ![(1 : ℝ), (19 / 50 : ℝ), (1 : ℝ)], ![(1 : ℝ), (13 / 25 : ℝ), (23 / 50 : ℝ)], ![(1 : ℝ), (13 / 25 : ℝ), (1 : ℝ)]]
set_option maxHeartbeats 0 in
private theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ))
    (hq2 : 0 ≤ (148412 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-329713 / 7735 : ℝ))
    (hq3 : 0 ≤ (-19756 / 595 : ℝ) * a + (-380 / 17 : ℝ) * m + (130707 / 2975 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (-19416 / 595 : ℝ) * a + (-380 / 17 : ℝ) * m + (129602 / 2975 : ℝ), (151064 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-332586 / 7735 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (-764 / 195 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (986 / 325 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ))
    (hq2 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ))
    (hq3 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-410286 / 191023 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (6214459 / 1910230 : ℝ), (182604 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (-899363 / 4775575 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (-2074 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (5431 / 10150 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ))
    (hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ))
    (hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ))
    (hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2566 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (34879 / 10150 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (479128 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-52008 / 96425 : ℝ), (-8590 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (187 / 266 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ), (4 / 7 : ℝ) * a + (-13 / 35 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ))
    (hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ))
    (hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (8378 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-576 / 875 : ℝ), (-5108 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (361 / 875 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (482 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-482 / 175 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ))
    (hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ))
    (hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (17252 / 14007 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (3641 / 4669 : ℝ), (50774 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-22023 / 23345 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (2074 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-2879 / 1015 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ))
    (hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ))
    (hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ))
    (hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (2566 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-746 / 1015 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-4 / 7 : ℝ) * a + (4 / 7 : ℝ), (-479128 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (169906 / 173565 : ℝ), (8590 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-3883 / 1197 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ))
    (hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-20 / 7 : ℝ) * a + (1557000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (30585956 / 8740949 : ℝ), (-4380000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (-152398 / 1248707 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (20 / 7 : ℝ) * a + (-4000 / 1327 : ℝ) * b + (-10811 / 9289 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ))
    (hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ))
    (hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ))
    (hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (-20 / 7 : ℝ) * a + (-4000 / 1327 : ℝ) * b + (32980 / 9289 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (-475 / 69 : ℝ) * a + (-122000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (693265 / 61042 : ℝ), (4705 / 483 : ℝ) * a + (-85000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5424221 / 427294 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ), (1000 / 1327 : ℝ) * b + (-230 / 1327 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ))
    (hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (150500 / 62073 : ℝ) * b + (-50 / 27 : ℝ) * m + (12230 / 20691 : ℝ), (-20 / 7 : ℝ) * a + (-417500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (184570 / 144837 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (20 / 7 : ℝ) * a + (4000 / 1573 : ℝ) * b + (-2693 / 847 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ))
    (hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-20 / 7 : ℝ) * a + (4000 / 1573 : ℝ) * b + (1300 / 847 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (-1000 / 1573 : ℝ) * b + (40 / 121 : ℝ), (20 / 7 : ℝ) * a + (-608500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-88810 / 144837 : ℝ), (2147500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-46259 / 20691 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ))
    (hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 29 : ℝ) * b + (-243770 / 154309 : ℝ) * m + (67039 / 26605 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (78470 / 154309 : ℝ) * m + (154597 / 186235 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (20 / 7 : ℝ) * a + (-7600 / 5321 : ℝ) * m + (-44701 / 37247 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ))
    (hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ))
    (hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-20 / 7 : ℝ) * a + (-7600 / 5321 : ℝ) * m + (130892 / 37247 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (31730 / 154309 : ℝ) * m + (-215777 / 186235 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ), (100 / 29 : ℝ) * b + (-11590 / 9077 : ℝ) * m + (-322 / 1565 : ℝ), (1900 / 5321 : ℝ) * m + (-874 / 5321 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ))
    (hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ))
    (hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1000 / 273 : ℝ) * b + (190000 / 103719 : ℝ) * m + (360 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-70300 / 103719 : ℝ) * m + (56360 / 34573 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (20 / 7 : ℝ) * a + (7600 / 4939 : ℝ) * m + (-117407 / 34573 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ))
    (hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ))
    (hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ))
    (hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-20 / 7 : ℝ) * a + (7600 / 4939 : ℝ) * m + (45580 / 34573 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (6460 / 34573 : ℝ) * m + (-70667 / 34573 : ℝ), (-1900 / 4939 : ℝ) * m + (1900 / 4939 : ℝ), (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (3040 / 3143 : ℝ) * m + (-3040 / 3143 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ))
    (hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ))
    (hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ))
    (hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (1844520 / 125783 : ℝ) * a + (-4854000 / 125783 : ℝ) * b + (-967100 / 125783 : ℝ) * m + (967100 / 125783 : ℝ), (-43000 / 2567 : ℝ) * a + (657000 / 17969 : ℝ) * b + (152000 / 17969 : ℝ) * m + (-14380 / 2567 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (28740 / 7399 : ℝ) * a + (-20000 / 7399 : ℝ) * b + (7600 / 7399 : ℝ) * m + (-21341 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
private theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ))
    (hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ))
    (hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ))
    (hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-13540 / 7399 : ℝ) * a + (-20000 / 7399 : ℝ) * b + (7600 / 7399 : ℝ) * m + (13540 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (35794 / 22197 : ℝ) * a + (-75280 / 22197 : ℝ) * b + (-27626 / 22197 : ℝ) * m + (34064 / 36995 : ℝ), (44726 / 22197 : ℝ) * a + (30280 / 22197 : ℝ) * b + (44726 / 22197 : ℝ) * m + (-131269 / 36995 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ), (-1900 / 7399 : ℝ) * a + (5000 / 7399 : ℝ) * b + (-1900 / 7399 : ℝ) * m + (1900 / 7399 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem coverage (a b m : ℝ)
    (h0 : (13 / 20 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-1 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (23 / 100 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-13 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-1 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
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
  by_cases hs1 : 0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ)
  ·
    by_cases hs2 : 0 ≤ (148412 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-329713 / 7735 : ℝ)
    ·
      by_cases hs3 : 0 ≤ (-19756 / 595 : ℝ) * a + (-380 / 17 : ℝ) * m + (130707 / 2975 : ℝ)
      ·
        have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
        have hq1 : 0 ≤ (-6128 / 1365 : ℝ) * a + (1000 / 273 : ℝ) * b + (-380 / 273 : ℝ) * m + (7747 / 2275 : ℝ) := by linarith
        have hq2 : 0 ≤ (148412 / 4641 : ℝ) * a + (-1000 / 273 : ℝ) * b + (110200 / 4641 : ℝ) * m + (-329713 / 7735 : ℝ) := by linarith
        have hq3 : 0 ≤ (-19756 / 595 : ℝ) * a + (-380 / 17 : ℝ) * m + (130707 / 2975 : ℝ) := by linarith
        exact tetra0 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs5 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
        ·
          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
          have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
          exact tetra12 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs7 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
          ·
            by_cases hs8 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
            ·
              have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
              have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs10 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
              ·
                by_cases hs11 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
                ·
                  by_cases hs12 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
                    have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
                    exact tetra3 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs14 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                      exact tetra12 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs16 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                      ·
                        by_cases hs17 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                          have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                          have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                          exact tetra5 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs19 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                            exact tetra6 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs21 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                            ·
                              have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                              have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                              exact tetra7 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs23 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                                have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                                exact tetra8 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                  have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                  exact tetra8 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs28 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                  have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs30 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                  ·
                    by_cases hs31 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                      have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs33 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs35 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs37 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                            have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                            exact tetra12 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs40 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs42 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs44 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs47 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs49 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs51 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                  have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs53 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs55 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs57 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                        exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs60 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)
      ·
        by_cases hs61 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
        ·
          have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ) := by linarith
          have hq2 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ) := by linarith
          have hq3 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs63 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
          ·
            by_cases hs64 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
            ·
              have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
              have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs67 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              by_cases hs68 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
                have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs70 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
                ·
                  by_cases hs71 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                    have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs73 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                    ·
                      by_cases hs74 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                        have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                        have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                        exact tetra5 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs76 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                          exact tetra6 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs78 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs80 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs83 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs85 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                        ·
                          by_cases hs86 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs88 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs90 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs92 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs95 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                          ·
                            by_cases hs96 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs98 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs100 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs103 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs105 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs108 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                    have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs110 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs112 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs114 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                          have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                          exact tetra11 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs116 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs118 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs121 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs123 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                  have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs125 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs127 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs129 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs131 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs133 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs136 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
        ·
          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
          have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
          exact tetra6 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs138 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
          ·
            by_cases hs139 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs141 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
              ·
                by_cases hs142 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                  have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs144 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                    have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                    exact tetra11 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs148 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
              have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
              have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs150 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs152 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
  ·
    by_cases hs155 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ)
    ·
      by_cases hs156 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ)
      ·
        by_cases hs157 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ)
        ·
          have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
          have hq1 : 0 ≤ (-2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (9201 / 10150 : ℝ) := by linarith
          have hq2 : 0 ≤ (-363176 / 955115 : ℝ) * a + (-102600 / 27289 : ℝ) * b + (1900 / 941 : ℝ) * m + (874422 / 4775575 : ℝ) := by linarith
          have hq3 : 0 ≤ (-74206 / 27289 : ℝ) * a + (8500 / 27289 : ℝ) * b + (-1900 / 941 : ℝ) * m + (989139 / 272890 : ℝ) := by linarith
          exact tetra1 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs159 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
          ·
            by_cases hs160 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)
            ·
              have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
              have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
              exact tetra2 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs162 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
                have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs164 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
                ·
                  by_cases hs165 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                    have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs167 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs169 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs171 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                        ·
                          by_cases hs172 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                          ·
                            have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                            have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                            exact tetra7 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs174 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                              have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                              have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                              exact tetra13 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs176 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs178 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs180 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs182 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs185 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                          ·
                            by_cases hs186 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs188 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                                exact tetra9 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs190 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs192 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs194 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs197 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs199 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs201 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs203 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs206 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                  ·
                    by_cases hs207 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs209 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs211 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs213 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                            have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                            exact tetra13 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs215 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs217 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs219 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs221 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs223 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs226 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs228 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs230 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs232 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                          ·
                            by_cases hs233 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs235 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs237 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs239 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ)
                                  ·
                                    by_cases hs240 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs242 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                          ·
                            have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                            have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                            have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                            exact tetra14 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs247 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              by_cases hs248 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
                have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs250 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                  have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs252 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs254 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                    ·
                      by_cases hs255 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs257 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs259 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                            have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs261 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs263 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                exact tetra10 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs265 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                ·
                                  by_cases hs266 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs268 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs271 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs274 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs276 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs278 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs280 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs282 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs284 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs287 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs289 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                ·
                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                  exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs291 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs293 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs295 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs297 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs299 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs301 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs303 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs306 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
        ·
          by_cases hs307 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
          ·
            have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
            have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs309 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
            ·
              by_cases hs310 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
                have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
                have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
                exact tetra3 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs312 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
                ·
                  by_cases hs313 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                    have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                    have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                    exact tetra4 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs315 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                      exact tetra13 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs317 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs319 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs321 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                            have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                            exact tetra8 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs323 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                              exact tetra9 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs325 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                              ·
                                by_cases hs326 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                  exact tetra10 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs328 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs330 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs333 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                  exact tetra11 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs335 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs338 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                    have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                    have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                    have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                    exact tetra5 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs340 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs342 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs344 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                          have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                          exact tetra12 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
              exact tetra8 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs348 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
          ·
            by_cases hs349 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs351 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
              ·
                by_cases hs352 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                  have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                  have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                  exact tetra4 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs354 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                    exact tetra13 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs356 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs358 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs360 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs362 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs364 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs366 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs368 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs371 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                  have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs373 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs375 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs377 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                        have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                        exact tetra12 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs380 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
              have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
              have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs382 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs384 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs386 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs388 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                      have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                      have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                      exact tetra9 a b m hq0 hq1 hq2 hq3
    ·
      by_cases hs391 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ)
      ·
        by_cases hs392 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ)
        ·
          by_cases hs393 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ)
          ·
            have hq0 : 0 ≤ (40 / 7 : ℝ) * a + (-26 / 7 : ℝ) := by linarith
            have hq1 : 0 ≤ (-10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (1429 / 1330 : ℝ) := by linarith
            have hq2 : 0 ≤ (-3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (38649 / 10150 : ℝ) := by linarith
            have hq3 : 0 ≤ (181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (-16193 / 96425 : ℝ) := by linarith
            exact tetra2 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs395 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs397 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
              ·
                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                exact tetra13 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs399 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                ·
                  by_cases hs400 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ)
                  ·
                    by_cases hs401 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                      have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                      have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                      have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                      exact tetra5 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs403 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                        have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                        exact tetra6 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs405 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                        ·
                          have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                          have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                          exact tetra7 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs407 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                          ·
                            by_cases hs408 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                              have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                              exact tetra8 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs410 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs412 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs414 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs416 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs418 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs420 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                          exact tetra14 a b m hq0 hq1 hq2 hq3
                                        ·
                                          have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                          exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs423 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                            ·
                              by_cases hs424 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                              ·
                                by_cases hs425 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                                  exact tetra9 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs427 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                                    exact tetra10 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs429 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                      exact tetra11 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs431 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                        exact tetra12 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs433 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                          exact tetra13 a b m hq0 hq1 hq2 hq3
                                        ·
                                          by_cases hs435 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                          ·
                                            have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                            have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                            have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                            have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                            exact tetra14 a b m hq0 hq1 hq2 hq3
                                          ·
                                            have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                            have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                            have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                            have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                            exact tetra15 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs438 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs440 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                    exact tetra11 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs442 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                      exact tetra12 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs444 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                        exact tetra13 a b m hq0 hq1 hq2 hq3
                                      ·
                                        by_cases hs446 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                        ·
                                          have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                          exact tetra14 a b m hq0 hq1 hq2 hq3
                                        ·
                                          have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                          have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                          have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                          have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                          exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                              have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                              have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                              exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs450 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                      have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                      exact tetra6 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs452 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs454 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                          have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                          exact tetra13 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs456 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs458 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs460 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs462 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs464 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs466 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs469 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs471 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                    ·
                      have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                      have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                      have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                      exact tetra7 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs473 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs475 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                        ·
                          by_cases hs476 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                            have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                            exact tetra9 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs478 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs480 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs482 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ)
                                ·
                                  by_cases hs483 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                    exact tetra12 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs485 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                      exact tetra13 a b m hq0 hq1 hq2 hq3
                                    ·
                                      by_cases hs487 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                        exact tetra14 a b m hq0 hq1 hq2 hq3
                                      ·
                                        have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                        have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                        have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                        have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                        exact tetra15 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs490 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs492 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs495 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs497 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs499 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                exact tetra15 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs501 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs503 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs506 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
          ·
            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
            have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
            have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
            exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs508 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
            ·
              by_cases hs509 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs511 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                  have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs513 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs515 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                    ·
                      by_cases hs516 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                      ·
                        have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                        have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                        exact tetra7 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs518 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                          have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                          exact tetra8 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs520 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                          ·
                            have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                            have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                            have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                            exact tetra13 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs522 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                              have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                              have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                              exact tetra15 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs524 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs526 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs528 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs530 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs533 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs535 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                          have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                          have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                          exact tetra13 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs537 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                          ·
                            by_cases hs538 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                              exact tetra10 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs540 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                              ·
                                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                                exact tetra11 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs542 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                  exact tetra12 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs544 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                    exact tetra13 a b m hq0 hq1 hq2 hq3
                                  ·
                                    by_cases hs546 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                      exact tetra14 a b m hq0 hq1 hq2 hq3
                                    ·
                                      have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                      have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                      have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                      have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                      exact tetra15 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs549 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs551 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs553 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs555 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs558 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs560 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs562 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs564 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                    ·
                      have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                      have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                      have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                      have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                      exact tetra8 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs566 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                        have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                        have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                        exact tetra13 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs568 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                          have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                          have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                          exact tetra15 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs570 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                            have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                            exact tetra11 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs572 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                            ·
                              have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                              have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                              have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                              exact tetra12 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs574 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                exact tetra13 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs576 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                  exact tetra14 a b m hq0 hq1 hq2 hq3
                                ·
                                  have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                  exact tetra15 a b m hq0 hq1 hq2 hq3
      ·
        by_cases hs579 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ)
        ·
          by_cases hs580 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ)
          ·
            by_cases hs581 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (582 / 175 : ℝ) * a + (50 / 7 : ℝ) * b + (-19 / 7 : ℝ) * m + (-582 / 175 : ℝ) := by linarith
              have hq2 : 0 ≤ (-3608 / 2625 : ℝ) * a + (-50 / 7 : ℝ) * b + (551 / 105 : ℝ) * m + (-139 / 875 : ℝ) := by linarith
              have hq3 : 0 ≤ (9878 / 2625 : ℝ) * a + (-38 / 15 : ℝ) * m + (-1076 / 875 : ℝ) := by linarith
              exact tetra3 a b m hq0 hq1 hq2 hq3
            ·
              have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
              have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
              have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
              exact tetra13 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs584 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
            ·
              by_cases hs585 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
                have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
                have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
                exact tetra4 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs587 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
                ·
                  have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                  have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                  have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                  have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                  exact tetra5 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs590 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
              ·
                have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs592 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
                ·
                  by_cases hs593 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                    have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                    exact tetra6 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                  have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                  exact tetra11 a b m hq0 hq1 hq2 hq3
        ·
          by_cases hs597 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ)
          ·
            by_cases hs598 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ)
            ·
              have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
              have hq1 : 0 ≤ (2654 / 1015 : ℝ) * a + (100 / 29 : ℝ) * b + (-3459 / 1015 : ℝ) := by linarith
              have hq2 : 0 ≤ (90794 / 70035 : ℝ) * a + (-8550 / 667 : ℝ) * b + (475 / 69 : ℝ) * m + (-35363 / 23345 : ℝ) := by linarith
              have hq3 : 0 ≤ (3608 / 2001 : ℝ) * a + (6250 / 667 : ℝ) * b + (-475 / 69 : ℝ) * m + (139 / 667 : ℝ) := by linarith
              exact tetra4 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs600 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs602 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs604 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ)
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
                  ·
                    by_cases hs606 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ)
                    ·
                      by_cases hs607 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ)
                      ·
                        have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                        have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (-2973 / 847 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (95500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (136690 / 144837 : ℝ) := by linarith
                        have hq3 : 0 ≤ (224500 / 73359 : ℝ) * b + (-50 / 27 : ℝ) * m + (490 / 1881 : ℝ) := by linarith
                        exact tetra8 a b m hq0 hq1 hq2 hq3
                      ·
                        by_cases hs609 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs611 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs613 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs615 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs617 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs619 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
                    ·
                      by_cases hs622 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ)
                      ·
                        by_cases hs623 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ)
                        ·
                          have hq0 : 0 ≤ (-10000 / 1573 : ℝ) * b + (400 / 121 : ℝ) := by linarith
                          have hq1 : 0 ≤ (2660500 / 806949 : ℝ) * b + (50 / 27 : ℝ) * m + (-53099 / 20691 : ℝ) := by linarith
                          have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (5000 / 1573 : ℝ) * b + (1020 / 847 : ℝ) := by linarith
                          have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-95500 / 806949 : ℝ) * b + (-50 / 27 : ℝ) * m + (-136690 / 144837 : ℝ) := by linarith
                          exact tetra9 a b m hq0 hq1 hq2 hq3
                        ·
                          by_cases hs625 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ)
                          ·
                            have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                            have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (-38583 / 37247 : ℝ) := by linarith
                            have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (100 / 29 : ℝ) * b + (23370 / 154309 : ℝ) * m + (185187 / 186235 : ℝ) := by linarith
                            have hq3 : 0 ≤ (-100 / 29 : ℝ) * b + (-298870 / 154309 : ℝ) * m + (71409 / 26605 : ℝ) := by linarith
                            exact tetra10 a b m hq0 hq1 hq2 hq3
                          ·
                            by_cases hs627 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ)
                            ·
                              have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                              have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                              have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                              have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                              exact tetra11 a b m hq0 hq1 hq2 hq3
                            ·
                              by_cases hs629 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ)
                              ·
                                have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                have hq1 : 0 ≤ (20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (-130707 / 34573 : ℝ) := by linarith
                                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (1000 / 273 : ℝ) * b + (-30400 / 103719 : ℝ) * m + (43060 / 34573 : ℝ) := by linarith
                                have hq3 : 0 ≤ (-1000 / 273 : ℝ) * b + (20900 / 9429 : ℝ) * m + (-140 / 449 : ℝ) := by linarith
                                exact tetra12 a b m hq0 hq1 hq2 hq3
                              ·
                                by_cases hs631 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ)
                                ·
                                  have hq0 : 0 ≤ (-19000 / 4939 : ℝ) * m + (19000 / 4939 : ℝ) := by linarith
                                  have hq1 : 0 ≤ (-19 / 7 : ℝ) * a + (50 / 7 : ℝ) * b + (46740 / 34573 : ℝ) * m + (-46740 / 34573 : ℝ) := by linarith
                                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (9500 / 4939 : ℝ) * m + (32280 / 34573 : ℝ) := by linarith
                                  have hq3 : 0 ≤ (39 / 7 : ℝ) * a + (-50 / 7 : ℝ) * b + (19760 / 34573 : ℝ) * m + (-83967 / 34573 : ℝ) := by linarith
                                  exact tetra13 a b m hq0 hq1 hq2 hq3
                                ·
                                  by_cases hs633 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ)
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (30640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (-23241 / 7399 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-2074700 / 125783 : ℝ) * a + (4514000 / 125783 : ℝ) * b + (1096300 / 125783 : ℝ) * m + (-736920 / 125783 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (1876820 / 125783 : ℝ) * a + (-4939000 / 125783 : ℝ) * b + (-934800 / 125783 : ℝ) * m + (934800 / 125783 : ℝ) := by linarith
                                    exact tetra14 a b m hq0 hq1 hq2 hq3
                                  ·
                                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                                    exact tetra15 a b m hq0 hq1 hq2 hq3
                      ·
                        have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                        have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                        have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                        have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                        exact tetra15 a b m hq0 hq1 hq2 hq3
          ·
            by_cases hs637 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ)
            ·
              by_cases hs638 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ)
              ·
                have hq0 : 0 ≤ (-40 / 7 : ℝ) * a + (40 / 7 : ℝ) := by linarith
                have hq1 : 0 ≤ (10642 / 3591 : ℝ) * a + (50 / 27 : ℝ) * m + (-4567 / 1197 : ℝ) := by linarith
                have hq2 : 0 ≤ (3146 / 1015 : ℝ) * a + (-100 / 29 : ℝ) * b + (-1326 / 1015 : ℝ) := by linarith
                have hq3 : 0 ≤ (-181588 / 520695 : ℝ) * a + (100 / 29 : ℝ) * b + (-50 / 27 : ℝ) * m + (70726 / 173565 : ℝ) := by linarith
                exact tetra5 a b m hq0 hq1 hq2 hq3
              ·
                by_cases hs640 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  by_cases hs642 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ)
                  ·
                    have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                    have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                    have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                    exact tetra7 a b m hq0 hq1 hq2 hq3
                  ·
                    have hq0 : 0 ≤ (-19000 / 7399 : ℝ) * a + (50000 / 7399 : ℝ) * b + (-19000 / 7399 : ℝ) * m + (19000 / 7399 : ℝ) := by linarith
                    have hq1 : 0 ≤ (50426 / 22197 : ℝ) * a + (15280 / 22197 : ℝ) * b + (50426 / 22197 : ℝ) * m + (-140769 / 36995 : ℝ) := by linarith
                    have hq2 : 0 ≤ (-11640 / 7399 : ℝ) * a + (-25000 / 7399 : ℝ) * b + (9500 / 7399 : ℝ) * m + (11640 / 7399 : ℝ) := by linarith
                    have hq3 : 0 ≤ (41494 / 22197 : ℝ) * a + (-90280 / 22197 : ℝ) * b + (-21926 / 22197 : ℝ) * m + (24564 / 36995 : ℝ) := by linarith
                    exact tetra15 a b m hq0 hq1 hq2 hq3
            ·
              by_cases hs645 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ)
              ·
                by_cases hs646 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ)
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-5321000 / 1248707 : ℝ) * b + (1900 / 941 : ℝ) * m + (64032 / 1248707 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (616000 / 1248707 : ℝ) * b + (-1900 / 941 : ℝ) * m + (32100966 / 8740949 : ℝ) := by linarith
                  have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (-9201 / 9289 : ℝ) := by linarith
                  exact tetra6 a b m hq0 hq1 hq2 hq3
                ·
                  have hq0 : 0 ≤ (10000 / 1327 : ℝ) * b + (-2300 / 1327 : ℝ) := by linarith
                  have hq1 : 0 ≤ (-20 / 7 : ℝ) * a + (-5000 / 1327 : ℝ) * b + (34590 / 9289 : ℝ) := by linarith
                  have hq2 : 0 ≤ (-475 / 69 : ℝ) * a + (-191000 / 91563 : ℝ) * b + (-475 / 69 : ℝ) * m + (703845 / 61042 : ℝ) := by linarith
                  have hq3 : 0 ≤ (4705 / 483 : ℝ) * a + (-154000 / 91563 : ℝ) * b + (475 / 69 : ℝ) * m + (-5350161 / 427294 : ℝ) := by linarith
                  exact tetra7 a b m hq0 hq1 hq2 hq3
              ·
                have hq0 : 0 ≤ (19000 / 5321 : ℝ) * m + (-8740 / 5321 : ℝ) := by linarith
                have hq1 : 0 ≤ (100 / 29 : ℝ) * b + (-252130 / 154309 : ℝ) * m + (-1104 / 26605 : ℝ) := by linarith
                have hq2 : 0 ≤ (-20 / 7 : ℝ) * a + (-9500 / 5321 : ℝ) * m + (137010 / 37247 : ℝ) := by linarith
                have hq3 : 0 ≤ (20 / 7 : ℝ) * a + (-100 / 29 : ℝ) * b + (-23370 / 154309 : ℝ) * m + (-185187 / 186235 : ℝ) := by linarith
                exact tetra11 a b m hq0 hq1 hq2 hq3
end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
