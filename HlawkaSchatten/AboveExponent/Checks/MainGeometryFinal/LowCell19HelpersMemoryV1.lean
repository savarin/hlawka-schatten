module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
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
theorem tetra1 (a b m : ℝ)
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
theorem tetra2 (a b m : ℝ)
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
theorem tetra3 (a b m : ℝ)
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
theorem tetra4 (a b m : ℝ)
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
theorem tetra5 (a b m : ℝ)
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
theorem tetra6 (a b m : ℝ)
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
theorem tetra7 (a b m : ℝ)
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
theorem tetra8 (a b m : ℝ)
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
theorem tetra9 (a b m : ℝ)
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
theorem tetra10 (a b m : ℝ)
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
theorem tetra11 (a b m : ℝ)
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
theorem tetra12 (a b m : ℝ)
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
theorem tetra13 (a b m : ℝ)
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
theorem tetra14 (a b m : ℝ)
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
theorem tetra15 (a b m : ℝ)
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

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell19
