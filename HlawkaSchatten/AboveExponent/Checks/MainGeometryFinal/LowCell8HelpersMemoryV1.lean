module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ))
    (hq1 : 0 ≤ (682180 / 70707 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-390688 / 70707 : ℝ))
    (hq2 : 0 ≤ (-2808200 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1194920 / 70707 : ℝ))
    (hq3 : 0 ≤ (6820 / 147 : ℝ) * a + (-50 / 3 : ℝ) * m + (-2965 / 147 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (6520 / 147 : ℝ) * a + (-50 / 3 : ℝ) * m + (-2785 / 147 : ℝ), (-2952500 / 70707 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (25000 / 1443 : ℝ) * m + (1281500 / 70707 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (76840 / 10101 : ℝ) * a + (2500 / 1443 : ℝ) * b + (-950 / 1443 : ℝ) * m + (-43444 / 10101 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ))
    (hq1 : 0 ≤ (7544 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-27532 / 8085 : ℝ))
    (hq2 : 0 ≤ (7451 / 1155 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-18328 / 5775 : ℝ))
    (hq3 : 0 ≤ (14041 / 2695 : ℝ) * a + (5 / 22 : ℝ) * b + (-25 / 11 : ℝ) * m + (-29873 / 13475 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (35657 / 8085 : ℝ) * a + (-115 / 66 : ℝ) * b + (25 / 33 : ℝ) * m + (-78796 / 40425 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (8541 / 2695 : ℝ) * a + (5 / 22 : ℝ) * b + (-25 / 11 : ℝ) * m + (-13373 / 13475 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (4244 / 1617 : ℝ) * a + (50 / 33 : ℝ) * b + (50 / 33 : ℝ) * m + (-17632 / 8085 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 49 : ℝ) * a + (480 / 49 : ℝ))
    (hq1 : 0 ≤ (163921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-58561 / 7350 : ℝ))
    (hq2 : 0 ≤ (6018 / 245 : ℝ) * a + (-5 : ℝ) * b + (-14379 / 1225 : ℝ))
    (hq3 : 0 ≤ (-7451 / 336 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (2291 / 210 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (-100 / 49 : ℝ) * a + (60 / 49 : ℝ), (5518 / 245 : ℝ) * a + (-5 : ℝ) * b + (-12879 / 1225 : ℝ), (-56957 / 2352 : ℝ) * a + (575 / 96 : ℝ) * b + (-125 / 48 : ℝ) * m + (17837 / 1470 : ℝ), (139921 / 11760 : ℝ) * a + (-95 / 96 : ℝ) * b + (125 / 48 : ℝ) * m + (-49561 / 7350 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ))
    (hq1 : 0 ≤ (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (29785 / 11253 : ℝ) * m + (-229081 / 112530 : ℝ))
    (hq2 : 0 ≤ (-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (62320 / 101277 : ℝ) * m + (777364 / 506385 : ℝ))
    (hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (23965 / 9207 : ℝ) * m + (-110239 / 92070 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1000 / 297 : ℝ) * a + (100 / 297 : ℝ) * b + (-11930 / 101277 : ℝ) * m + (948139 / 506385 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (1565 / 837 : ℝ) * m + (-7199 / 8370 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (50 / 33 : ℝ) * a + (50 / 33 : ℝ) * b + (21535 / 11253 : ℝ) * m + (-191131 / 112530 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-2000 / 341 : ℝ) * m + (920 / 341 : ℝ))
    (hq1 : 0 ≤ (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (1497875 / 492063 : ℝ) * m + (-1028179 / 984126 : ℝ))
    (hq2 : 0 ≤ (-50 / 3 : ℝ) * a + (6125 / 1023 : ℝ) * m + (14825 / 2046 : ℝ))
    (hq3 : 0 ≤ (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1558000 / 492063 : ℝ) * m + (-3886820 / 492063 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-50 / 3 : ℝ) * a + (5375 / 1023 : ℝ) * m + (15515 / 2046 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (25000 / 1443 : ℝ) * a + (-2500 / 1443 : ℝ) * b + (-1918750 / 492063 : ℝ) * m + (-3720875 / 492063 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-250 / 341 : ℝ) * m + (115 / 341 : ℝ), (-950 / 1443 : ℝ) * a + (2500 / 1443 : ℝ) * b + (103375 / 44733 : ℝ) * m + (-63299 / 89466 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (112300 / 158169 : ℝ) * a + (367000 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ))
    (hq2 : 0 ≤ (-12136400 / 3637887 : ℝ) * a + (1112500 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ))
    (hq3 : 0 ≤ (-170500 / 110239 : ℝ) * a + (170500 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-10238900 / 3637887 : ℝ) * a + (-785000 / 3637887 : ℝ) * b + (500 / 759 : ℝ) * m + (50 / 33 : ℝ), (-113000 / 110239 : ℝ) * a + (113000 / 110239 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (194800 / 158169 : ℝ) * a + (284500 / 158169 : ℝ) * b + (50 / 33 : ℝ) * m + (-50 / 33 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 4793 : ℝ) * a + (-20000 / 4793 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-276365 / 57516 : ℝ) * a + (650125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ))
    (hq2 : 0 ≤ (-60180 / 4793 : ℝ) * a + (12250 / 4793 : ℝ) * b + (6 : ℝ))
    (hq3 : 0 ≤ (758525 / 57516 : ℝ) * a + (-278125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (-57680 / 4793 : ℝ) * a + (9750 / 4793 : ℝ) * b + (6 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (2500 / 4793 : ℝ) * a + (-2500 / 4793 : ℝ) * b + (0 : ℝ), (788525 / 57516 : ℝ) * a + (-398125 / 230064 : ℝ) * b + (-125 / 48 : ℝ) * m + (-575 / 96 : ℝ), (-246365 / 57516 : ℝ) * a + (530125 / 230064 : ℝ) * b + (125 / 48 : ℝ) * m + (95 / 96 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ))
    (hq1 : 0 ≤ (-199400 / 22923 : ℝ) * a + (-114500 / 22923 : ℝ) * b + (-199400 / 22923 : ℝ) * m + (199400 / 22923 : ℝ))
    (hq2 : 0 ≤ (530900 / 22923 : ℝ) * a + (446000 / 22923 : ℝ) * b + (912950 / 22923 : ℝ) * m + (-683720 / 22923 : ℝ))
    (hq3 : 0 ≤ (-170500 / 7641 : ℝ) * a + (-170500 / 7641 : ℝ) * b + (-297850 / 7641 : ℝ) * m + (229081 / 7641 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-176900 / 22923 : ℝ) * a + (-92000 / 22923 : ℝ) * b + (-176900 / 22923 : ℝ) * m + (176900 / 22923 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (553400 / 22923 : ℝ) * a + (468500 / 22923 : ℝ) * b + (935450 / 22923 : ℝ) * m + (-706220 / 22923 : ℝ), (-163000 / 7641 : ℝ) * a + (-163000 / 7641 : ℝ) * b + (-290350 / 7641 : ℝ) * m + (221581 / 7641 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ))
    (hq1 : 0 ≤ (-377200 / 84051 : ℝ) * a + (-122500 / 84051 : ℝ) * b + (-122500 / 84051 : ℝ) * m + (275320 / 84051 : ℝ))
    (hq2 : 0 ≤ (-43895 / 84051 : ℝ) * a + (-336800 / 84051 : ℝ) * b + (-253345 / 168102 : ℝ) * m + (161057 / 84051 : ℝ))
    (hq3 : 0 ≤ (-26545 / 9339 : ℝ) * a + (-22300 / 9339 : ℝ) * b + (-91295 / 18678 : ℝ) * m + (34186 / 9339 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-294700 / 84051 : ℝ) * a + (-40000 / 84051 : ℝ) * b + (-40000 / 84051 : ℝ) * m + (192820 / 84051 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (38605 / 84051 : ℝ) * a + (-254300 / 84051 : ℝ) * b + (-88345 / 168102 : ℝ) * m + (78557 / 84051 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (-52135 / 28017 : ℝ) * a + (-39400 / 28017 : ℝ) * b + (-218885 / 56034 : ℝ) * m + (75058 / 28017 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 2547 : ℝ) * a + (20000 / 2547 : ℝ) * b + (20000 / 2547 : ℝ) * m + (-20000 / 2547 : ℝ))
    (hq1 : 0 ≤ (-96500 / 19527 : ℝ) * a + (-96500 / 19527 : ℝ) * b + (-2350 / 849 : ℝ) * m + (96500 / 19527 : ℝ))
    (hq2 : 0 ≤ (-11230 / 2547 : ℝ) * a + (-36700 / 2547 : ℝ) * b + (-23965 / 2547 : ℝ) * m + (23965 / 2547 : ℝ))
    (hq3 : 0 ≤ (87790 / 58581 : ℝ) * a + (673600 / 58581 : ℝ) * b + (11015 / 2547 : ℝ) * m + (-322114 / 58581 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-232000 / 58581 : ℝ) * a + (-232000 / 58581 : ℝ) * b + (-4550 / 2547 : ℝ) * m + (232000 / 58581 : ℝ), (48430 / 19527 : ℝ) * a + (243700 / 19527 : ℝ) * b + (4505 / 849 : ℝ) * m + (-126538 / 19527 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (-970 / 283 : ℝ) * a + (-3800 / 283 : ℝ) * b + (-2385 / 283 : ℝ) * m + (2385 / 283 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ), (2500 / 2547 : ℝ) * a + (2500 / 2547 : ℝ) * b + (2500 / 2547 : ℝ) * m + (-2500 / 2547 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (-76000 / 72873 : ℝ) * a + (200000 / 72873 : ℝ) * b + (-76000 / 72873 : ℝ) * m + (76000 / 72873 : ℝ))
    (hq1 : 0 ≤ (997000 / 72873 : ℝ) * a + (572500 / 72873 : ℝ) * b + (997000 / 72873 : ℝ) * m + (-997000 / 72873 : ℝ))
    (hq2 : 0 ≤ (-3410900 / 218619 : ℝ) * a + (-612500 / 218619 : ℝ) * b + (232750 / 218619 : ℝ) * m + (1953440 / 218619 : ℝ))
    (hq3 : 0 ≤ (647900 / 218619 : ℝ) * a + (-1705000 / 218619 : ℝ) * b + (-2995750 / 218619 : ℝ) * m + (1028179 / 218619 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-9500 / 72873 : ℝ) * a + (25000 / 72873 : ℝ) * b + (-9500 / 72873 : ℝ) * m + (9500 / 72873 : ℝ), (-9500 / 72873 : ℝ) * a + (25000 / 72873 : ℝ) * b + (-9500 / 72873 : ℝ) * m + (9500 / 72873 : ℝ), (-3439400 / 218619 : ℝ) * a + (-537500 / 218619 : ℝ) * b + (204250 / 218619 : ℝ) * m + (1981940 / 218619 : ℝ), (619400 / 218619 : ℝ) * a + (-1630000 / 218619 : ℝ) * b + (-3024250 / 218619 : ℝ) * m + (1056679 / 218619 : ℝ), (987500 / 72873 : ℝ) * a + (597500 / 72873 : ℝ) * b + (987500 / 72873 : ℝ) * m + (-987500 / 72873 : ℝ), (-9500 / 72873 : ℝ) * a + (25000 / 72873 : ℝ) * b + (-9500 / 72873 : ℝ) * m + (9500 / 72873 : ℝ), (-9500 / 72873 : ℝ) * a + (25000 / 72873 : ℝ) * b + (-9500 / 72873 : ℝ) * m + (9500 / 72873 : ℝ), (-9500 / 72873 : ℝ) * a + (25000 / 72873 : ℝ) * b + (-9500 / 72873 : ℝ) * m + (9500 / 72873 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-380000 / 351117 : ℝ) * a + (-380000 / 351117 : ℝ) * b + (1000000 / 351117 : ℝ) * m + (380000 / 351117 : ℝ))
    (hq1 : 0 ≤ (482500 / 117039 : ℝ) * a + (482500 / 117039 : ℝ) * b + (270250 / 117039 : ℝ) * m + (-482500 / 117039 : ℝ))
    (hq2 : 0 ≤ (2210920 / 351117 : ℝ) * a + (-1300250 / 351117 : ℝ) * b + (-1198250 / 351117 : ℝ) * m + (-455335 / 351117 : ℝ))
    (hq3 : 0 ≤ (-3278420 / 351117 : ℝ) * a + (232750 / 351117 : ℝ) * b + (-612500 / 351117 : ℝ) * m + (1873952 / 351117 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-85280 / 9003 : ℝ) * a + (4750 / 9003 : ℝ) * b + (-12500 / 9003 : ℝ) * m + (49268 / 9003 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ), (240380 / 39013 : ℝ) * a + (-149750 / 39013 : ℝ) * b + (-119250 / 39013 : ℝ) * m + (-45315 / 39013 : ℝ), (1400000 / 351117 : ℝ) * a + (1400000 / 351117 : ℝ) * b + (935750 / 351117 : ℝ) * m + (-1400000 / 351117 : ℝ), (-47500 / 351117 : ℝ) * a + (-47500 / 351117 : ℝ) * b + (125000 / 351117 : ℝ) * m + (47500 / 351117 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell8
