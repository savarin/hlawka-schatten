module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-164284 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2842294 / 534375 : ℝ))
    (hq2 : 0 ≤ (81968 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1738988 / 106875 : ℝ))
    (hq3 : 0 ≤ (-2686 / 125 : ℝ) * a + (-10 : ℝ) * m + (57351 / 3125 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2561 / 125 : ℝ) * a + (-10 : ℝ) * m + (55351 / 3125 : ℝ), (86243 / 4275 : ℝ) * a + (-500 / 171 : ℝ) * b + (100 / 9 : ℝ) * m + (-1807388 / 106875 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (-142909 / 21375 : ℝ) * a + (500 / 171 : ℝ) * b + (-10 / 9 : ℝ) * m + (2500294 / 534375 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-163 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (4807 / 7500 : ℝ))
    (hq2 : 0 ≤ (-5443 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (477727 / 135000 : ℝ))
    (hq3 : 0 ≤ (-5123 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (434747 / 135000 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-4093 / 1350 : ℝ) * a + (-575 / 216 : ℝ) * b + (25 / 216 : ℝ) * m + (391327 / 135000 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (-3773 / 1350 : ℝ) * a + (125 / 216 : ℝ) * b + (-475 / 216 : ℝ) * m + (348347 / 135000 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (-88 / 75 : ℝ) * a + (25 / 12 : ℝ) * b + (25 / 12 : ℝ) * m + (7 / 7500 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (10 : ℝ) * a + (-32 / 5 : ℝ))
    (hq1 : 0 ≤ (-37328 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (639998 / 141375 : ℝ))
    (hq2 : 0 ≤ (-402 / 5 : ℝ) * a + (-50 : ℝ) * b + (8807 / 125 : ℝ))
    (hq3 : 0 ≤ (87088 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1910908 / 28275 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (-397 / 5 : ℝ) * a + (-50 : ℝ) * b + (8727 / 125 : ℝ), (88219 / 1131 : ℝ) * a + (57500 / 1131 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-1929004 / 28275 : ℝ), (-31673 / 5655 : ℝ) * a + (-950 / 1131 : ℝ) * b + (2500 / 1131 : ℝ) * m + (549518 / 141375 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ), (1 : ℝ) * a + (-16 / 25 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (116784 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2357464 / 415625 : ℝ))
    (hq2 : 0 ≤ (-41768 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (687128 / 249375 : ℝ))
    (hq3 : 0 ≤ (2686 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-42031 / 9375 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (2311 / 375 : ℝ) * a + (-10 / 3 : ℝ) * m + (-34156 / 9375 : ℝ), (-51743 / 9975 : ℝ) * a + (-500 / 133 : ℝ) * b + (100 / 21 : ℝ) * m + (896603 / 249375 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (100159 / 16625 : ℝ) * a + (500 / 133 : ℝ) * b + (-10 / 7 : ℝ) * m + (-2008339 / 415625 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (1902 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-42442 / 10625 : ℝ))
    (hq2 : 0 ≤ (4171 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-58841 / 42500 : ℝ))
    (hq3 : 0 ≤ (5221 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-85891 / 42500 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (2471 / 1700 : ℝ) * a + (-575 / 136 : ℝ) * b + (275 / 136 : ℝ) * m + (-23141 / 42500 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (3521 / 1700 : ℝ) * a + (375 / 136 : ℝ) * b + (-475 / 136 : ℝ) * m + (-50191 / 42500 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (1477 / 425 : ℝ) * a + (25 / 17 : ℝ) * b + (25 / 17 : ℝ) * m + (-33517 / 10625 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (-10 : ℝ) * a + (42 / 5 : ℝ))
    (hq1 : 0 ≤ (27828 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-565388 / 117625 : ℝ))
    (hq2 : 0 ≤ (402 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-6067 / 1375 : ℝ))
    (hq3 : 0 ≤ (-33368 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (470728 / 258775 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (-1 : ℝ) * a + (21 / 25 : ℝ), (347 / 55 : ℝ) * a + (-50 / 11 : ℝ) * b + (-4912 / 1375 : ℝ), (-43719 / 10351 : ℝ) * a + (57500 / 10351 : ℝ) * b + (-2500 / 941 : ℝ) * m + (688099 / 258775 : ℝ), (23123 / 4705 : ℝ) * a + (-950 / 941 : ℝ) * b + (2500 / 941 : ℝ) * m + (-466583 / 117625 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (625 / 201 : ℝ) * b + (-8807 / 2010 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (35375 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (7101977 / 2273310 : ℝ))
    (hq3 : 0 ≤ (671500 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (-24020 / 227331 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (530125 / 227331 : ℝ) * b + (-2500 / 1131 : ℝ) * m + (59405 / 454662 : ℝ), (-5 : ℝ) * a + (-106000 / 227331 : ℝ) * b + (2500 / 1131 : ℝ) * m + (3819601 / 1136655 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (5 : ℝ) * a + (500 / 201 : ℝ) * b + (-4166 / 1005 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-1250 / 201 : ℝ) * b + (475 / 201 : ℝ))
    (hq1 : 0 ≤ (-950 / 941 : ℝ) * a + (623500 / 189141 : ℝ) * b + (2500 / 941 : ℝ) * m + (-118541 / 189141 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (625 / 201 : ℝ) * b + (6067 / 2010 : ℝ))
    (hq3 : 0 ≤ (5655 / 941 : ℝ) * a + (-35375 / 189141 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-7101977 / 1891410 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-5 : ℝ) * a + (500 / 201 : ℝ) * b + (3271 / 1005 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (-125 / 201 : ℝ) * b + (95 / 402 : ℝ), (5655 / 941 : ℝ) * a + (-51000 / 63047 : ℝ) * b + (-2500 / 941 : ℝ) * m + (-1109167 / 315235 : ℝ), (-950 / 941 : ℝ) * a + (168625 / 63047 : ℝ) * b + (2500 / 941 : ℝ) * m + (-49229 / 126094 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ))
    (hq1 : 0 ≤ (5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (-57351 / 13430 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (625 / 4503 : ℝ) * m + (408653 / 135090 : ℝ))
    (hq3 : 0 ≤ (-500 / 171 : ℝ) * b + (167500 / 76551 : ℝ) * m + (24020 / 229653 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-500 / 171 : ℝ) * b + (131875 / 76551 : ℝ) * m + (146365 / 459306 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-5 : ℝ) * a + (500 / 171 : ℝ) * b + (-25000 / 76551 : ℝ) * m + (3719363 / 1148265 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (5 : ℝ) * a + (2500 / 1343 : ℝ) * m + (-27238 / 6715 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (-6250 / 1343 : ℝ) * m + (2875 / 1343 : ℝ))
    (hq1 : 0 ≤ (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (447500 / 178619 : ℝ) * m + (-48613 / 127585 : ℝ))
    (hq2 : 0 ≤ (-5 : ℝ) * a + (3125 / 1343 : ℝ) * m + (42031 / 13430 : ℝ))
    (hq3 : 0 ≤ (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-1875 / 10507 : ℝ) * m + (-58379 / 15010 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-5 : ℝ) * a + (2500 / 1343 : ℝ) * m + (22453 / 6715 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (45 / 7 : ℝ) * a + (-500 / 133 : ℝ) * b + (-115000 / 178619 : ℝ) * m + (-468909 / 127585 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-625 / 1343 : ℝ) * m + (575 / 2686 : ℝ), (-10 / 7 : ℝ) * a + (500 / 133 : ℝ) * b + (364375 / 178619 : ℝ) * m + (-42601 / 255170 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ))
    (hq1 : 0 ≤ (-9510 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (42442 / 6385 : ℝ))
    (hq2 : 0 ≤ (23645 / 2554 : ℝ) * a + (-10175 / 5108 : ℝ) * b + (10875 / 2554 : ℝ) * m + (-95239 / 12770 : ℝ))
    (hq3 : 0 ≤ (-17125 / 2554 : ℝ) * a + (-2325 / 5108 : ℝ) * b + (-17125 / 2554 : ℝ) * m + (17125 / 2554 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-8885 / 1277 : ℝ) * a + (-2500 / 1277 : ℝ) * b + (-2500 / 1277 : ℝ) * m + (39317 / 6385 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (24895 / 2554 : ℝ) * a + (-7675 / 5108 : ℝ) * b + (12125 / 2554 : ℝ) * m + (-101489 / 12770 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (-15875 / 2554 : ℝ) * a + (175 / 5108 : ℝ) * b + (-15875 / 2554 : ℝ) * m + (15875 / 2554 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (6250 / 1277 : ℝ) * a + (6250 / 1277 : ℝ) * b + (6250 / 1277 : ℝ) * m + (-6250 / 1277 : ℝ))
    (hq1 : 0 ≤ (-38300 / 11493 : ℝ) * a + (-38300 / 11493 : ℝ) * b + (-2125 / 3831 : ℝ) * m + (38300 / 11493 : ℝ))
    (hq2 : 0 ≤ (3260 / 1277 : ℝ) * a + (-3125 / 1277 : ℝ) * b + (-3125 / 1277 : ℝ) * m + (-4807 / 6385 : ℝ))
    (hq3 : 0 ≤ (-47290 / 11493 : ℝ) * a + (10175 / 11493 : ℝ) * b + (-7250 / 3831 : ℝ) * m + (190478 / 57465 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-32675 / 11493 : ℝ) * a + (-32675 / 11493 : ℝ) * b + (-250 / 3831 : ℝ) * m + (32675 / 11493 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (-41665 / 11493 : ℝ) * a + (15800 / 11493 : ℝ) * b + (-5375 / 3831 : ℝ) * m + (162353 / 57465 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (3885 / 1277 : ℝ) * a + (-2500 / 1277 : ℝ) * b + (-2500 / 1277 : ℝ) * m + (-7932 / 6385 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ), (625 / 1277 : ℝ) * a + (625 / 1277 : ℝ) * b + (625 / 1277 : ℝ) * m + (-625 / 1277 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra12 (a b m : ℝ)
    (hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ))
    (hq1 : 0 ≤ (410710 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (-1421147 / 351335 : ℝ))
    (hq2 : 0 ≤ (-547130 / 70267 : ℝ) * a + (515250 / 70267 : ℝ) * b + (506875 / 70267 : ℝ) * m + (838441 / 351335 : ℝ))
    (hq3 : 0 ≤ (255170 / 70267 : ℝ) * a + (-671500 / 70267 : ℝ) * b + (-447500 / 70267 : ℝ) * m + (340291 / 351335 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(243295 / 70267 : ℝ) * a + (-640250 / 70267 : ℝ) * b + (-459375 / 70267 : ℝ) * m + (399666 / 351335 : ℝ), (-559005 / 70267 : ℝ) * a + (546500 / 70267 : ℝ) * b + (495000 / 70267 : ℝ) * m + (897816 / 351335 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (398835 / 70267 : ℝ) * a + (-125000 / 70267 : ℝ) * b + (47500 / 70267 : ℝ) * m + (-1361772 / 351335 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra13 (a b m : ℝ)
    (hq0 : 0 ≤ (-118750 / 70267 : ℝ) * a + (312500 / 70267 : ℝ) * b + (-118750 / 70267 : ℝ) * m + (118750 / 70267 : ℝ))
    (hq1 : 0 ≤ (685000 / 210801 : ℝ) * a + (15500 / 70267 : ℝ) * b + (685000 / 210801 : ℝ) * m + (-685000 / 210801 : ℝ))
    (hq2 : 0 ≤ (-291960 / 70267 : ℝ) * a + (-156250 / 70267 : ℝ) * b + (59375 / 70267 : ℝ) * m + (1178732 / 351335 : ℝ))
    (hq3 : 0 ≤ (547130 / 210801 : ℝ) * a + (-171750 / 70267 : ℝ) * b + (-506875 / 210801 : ℝ) * m + (-838441 / 1054005 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-303835 / 70267 : ℝ) * a + (-125000 / 70267 : ℝ) * b + (47500 / 70267 : ℝ) * m + (1238107 / 351335 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (511505 / 210801 : ℝ) * a + (-140500 / 70267 : ℝ) * b + (-542500 / 210801 : ℝ) * m + (-660316 / 1054005 : ℝ), (649375 / 210801 : ℝ) * a + (46750 / 70267 : ℝ) * b + (649375 / 210801 : ℝ) * m + (-649375 / 210801 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ), (-11875 / 70267 : ℝ) * a + (31250 / 70267 : ℝ) * b + (-11875 / 70267 : ℝ) * m + (11875 / 70267 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra14 (a b m : ℝ)
    (hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ))
    (hq1 : 0 ≤ (766000 / 179179 : ℝ) * a + (766000 / 179179 : ℝ) * b + (127500 / 179179 : ℝ) * m + (-766000 / 179179 : ℝ))
    (hq2 : 0 ≤ (20040 / 13783 : ℝ) * a + (-48875 / 13783 : ℝ) * b + (-36250 / 13783 : ℝ) * m + (23847 / 68915 : ℝ))
    (hq3 : 0 ≤ (-69570 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (282694 / 81445 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-71945 / 16289 : ℝ) * a + (9500 / 16289 : ℝ) * b + (-25000 / 16289 : ℝ) * m + (294569 / 81445 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (33485 / 25597 : ℝ) * a + (-94500 / 25597 : ℝ) * b + (-57500 / 25597 : ℝ) * m + (62948 / 127985 : ℝ), (739875 / 179179 : ℝ) * a + (739875 / 179179 : ℝ) * b + (196250 / 179179 : ℝ) * m + (-739875 / 179179 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra15 (a b m : ℝ)
    (hq0 : 0 ≤ (-23750 / 16289 : ℝ) * a + (-23750 / 16289 : ℝ) * b + (62500 / 16289 : ℝ) * m + (23750 / 16289 : ℝ))
    (hq1 : 0 ≤ (93320 / 16289 : ℝ) * a + (11875 / 16289 : ℝ) * b + (-31250 / 16289 : ℝ) * m + (-319999 / 81445 : ℝ))
    (hq2 : 0 ≤ (190950 / 16289 : ℝ) * a + (-623500 / 16289 : ℝ) * b + (-502500 / 16289 : ℝ) * m + (118541 / 16289 : ℝ))
    (hq3 : 0 ≤ (-20040 / 1253 : ℝ) * a + (48875 / 1253 : ℝ) * b + (36250 / 1253 : ℝ) * m + (-23847 / 6265 : ℝ))
    : ∃ w : Fin 10 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (188575 / 16289 : ℝ) * a + (-625875 / 16289 : ℝ) * b + (-496250 / 16289 : ℝ) * m + (120916 / 16289 : ℝ), (-262895 / 16289 : ℝ) * a + (633000 / 16289 : ℝ) * b + (477500 / 16289 : ℝ) * m + (-298136 / 81445 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ), (90945 / 16289 : ℝ) * a + (9500 / 16289 : ℝ) * b + (-25000 / 16289 : ℝ) * m + (-308124 / 81445 : ℝ), (-2375 / 16289 : ℝ) * a + (-2375 / 16289 : ℝ) * b + (6250 / 16289 : ℝ) * m + (2375 / 16289 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell1
