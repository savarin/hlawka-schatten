module
public import HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0DataMemoryV1
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0
set_option maxHeartbeats 0 in
theorem tetra0 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 61 : ℝ) * a + (512 / 61 : ℝ))
    (hq1 : 0 ≤ (666492 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-10142322 / 2295125 : ℝ))
    (hq2 : 0 ≤ (-305952 / 18361 : ℝ) * a + (-500 / 301 : ℝ) * b + (3200 / 301 : ℝ) * m + (3138432 / 459025 : ℝ))
    (hq3 : 0 ≤ (6868 / 305 : ℝ) * a + (-10 : ℝ) * m + (-74813 / 7625 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (6368 / 305 : ℝ) * a + (-10 : ℝ) * m + (-66813 / 7625 : ℝ), (-336052 / 18361 : ℝ) * a + (-500 / 301 : ℝ) * b + (3200 / 301 : ℝ) * m + (3620032 / 459025 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (515992 / 91805 : ℝ) * a + (500 / 301 : ℝ) * b + (-190 / 301 : ℝ) * m + (-7734322 / 2295125 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra1 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 61 : ℝ) * a + (512 / 61 : ℝ))
    (hq1 : 0 ≤ (9372 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-177402 / 56425 : ℝ))
    (hq2 : 0 ≤ (35188 / 6771 : ℝ) * a + (-575 / 333 : ℝ) * b + (350 / 333 : ℝ) * m + (-457783 / 169275 : ℝ))
    (hq3 : 0 ≤ (25496 / 6771 : ℝ) * a + (125 / 333 : ℝ) * b + (-800 / 333 : ℝ) * m + (-261536 / 169275 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (24088 / 6771 : ℝ) * a + (-575 / 333 : ℝ) * b + (350 / 333 : ℝ) * m + (-280183 / 169275 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (236 / 111 : ℝ) * a + (125 / 333 : ℝ) * b + (-800 / 333 : ℝ) * m + (-1376 / 2775 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (5672 / 2257 : ℝ) * a + (50 / 37 : ℝ) * b + (50 / 37 : ℝ) * m + (-118202 / 56425 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra2 (a b m : ℝ)
    (hq0 : 0 ≤ (-800 / 61 : ℝ) * a + (512 / 61 : ℝ))
    (hq1 : 0 ≤ (154410 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-936069 / 134810 : ℝ))
    (hq2 : 0 ≤ (6680 / 427 : ℝ) * a + (-25 / 7 : ℝ) * b + (-16496 / 2135 : ℝ))
    (hq3 : 0 ≤ (-1319550 / 94367 : ℝ) * a + (14375 / 3094 : ℝ) * b + (-625 / 221 : ℝ) * m + (1373349 / 188734 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (-100 / 61 : ℝ) * a + (64 / 61 : ℝ), (5980 / 427 : ℝ) * a + (-25 / 7 : ℝ) * b + (-14256 / 2135 : ℝ), (-1474250 / 94367 : ℝ) * a + (14375 / 3094 : ℝ) * b + (-625 / 221 : ℝ) * m + (1571365 / 188734 : ℝ), (132310 / 13481 : ℝ) * a + (-475 / 442 : ℝ) * b + (625 / 221 : ℝ) * m + (-794629 / 134810 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra3 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ))
    (hq1 : 0 ≤ (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (164875 / 63529 : ℝ) * m + (-244403 / 127058 : ℝ))
    (hq2 : 0 ≤ (-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (770000 / 1715283 : ℝ) * m + (2612776 / 1715283 : ℝ))
    (hq3 : 0 ≤ (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (128875 / 46359 : ℝ) * m + (-118565 / 92718 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-3200 / 999 : ℝ) * a + (500 / 999 : ℝ) * b + (-478750 / 1715283 : ℝ) * m + (3187201 / 1715283 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (50 / 27 : ℝ) * a + (-50 / 27 : ℝ) * b + (95125 / 46359 : ℝ) * m + (-87515 / 92718 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (50 / 37 : ℝ) * a + (50 / 37 : ℝ) * b + (118625 / 63529 : ℝ) * m + (-201853 / 127058 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra4 (a b m : ℝ)
    (hq0 : 0 ≤ (-10000 / 1717 : ℝ) * m + (4600 / 1717 : ℝ))
    (hq1 : 0 ≤ (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (212125 / 73831 : ℝ) * m + (-5068783 / 5168170 : ℝ))
    (hq2 : 0 ≤ (-10 : ℝ) * a + (7625 / 1717 : ℝ) * m + (74813 / 17170 : ℝ))
    (hq3 : 0 ≤ (3200 / 301 : ℝ) * a + (-500 / 301 : ℝ) * b + (-110000 / 73831 : ℝ) * m + (-2612776 / 516817 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-10 : ℝ) * a + (375 / 101 : ℝ) * m + (4739 / 1010 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (3200 / 301 : ℝ) * a + (-500 / 301 : ℝ) * b + (-163750 / 73831 : ℝ) * m + (-2439701 / 516817 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-1250 / 1717 : ℝ) * m + (575 / 1717 : ℝ), (-190 / 301 : ℝ) * a + (500 / 301 : ℝ) * b + (158375 / 73831 : ℝ) * m + (-3338033 / 5168170 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra5 (a b m : ℝ)
    (hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (19940 / 38147 : ℝ) * a + (83160 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ))
    (hq2 : 0 ≤ (-2592040 / 877381 : ℝ) * a + (220740 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ))
    (hq3 : 0 ≤ (-34340 / 23713 : ℝ) * a + (34340 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-2166540 / 877381 : ℝ) * a + (-204760 / 877381 : ℝ) * b + (700 / 851 : ℝ) * m + (50 / 37 : ℝ), (-22840 / 23713 : ℝ) * a + (22840 / 23713 : ℝ) * b + (-50 / 23 : ℝ) * m + (1 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (38440 / 38147 : ℝ) * a + (64660 / 38147 : ℝ) * b + (50 / 37 : ℝ) * m + (-50 / 37 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra6 (a b m : ℝ)
    (hq0 : 0 ≤ (4000 / 1031 : ℝ) * a + (-4000 / 1031 : ℝ) * b + (0 : ℝ))
    (hq1 : 0 ≤ (-1089350 / 227851 : ℝ) * a + (46125 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ))
    (hq2 : 0 ≤ (-66800 / 7217 : ℝ) * a + (15250 / 7217 : ℝ) * b + (32 / 7 : ℝ))
    (hq3 : 0 ≤ (16200250 / 1594957 : ℝ) * a + (-106125 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (-63300 / 7217 : ℝ) * a + (11750 / 7217 : ℝ) * b + (32 / 7 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (500 / 1031 : ℝ) * a + (-500 / 1031 : ℝ) * b + (0 : ℝ), (16973750 / 1594957 : ℝ) * a + (-165625 / 122689 : ℝ) * b + (-625 / 221 : ℝ) * m + (-14375 / 3094 : ℝ), (-978850 / 227851 : ℝ) * a + (37625 / 17527 : ℝ) * b + (625 / 221 : ℝ) * m + (475 / 442 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra7 (a b m : ℝ)
    (hq0 : 0 ≤ (-76000 / 67559 : ℝ) * a + (-76000 / 67559 : ℝ) * b + (200000 / 67559 : ℝ) * m + (76000 / 67559 : ℝ))
    (hq1 : 0 ≤ (1441500 / 472913 : ℝ) * a + (1441500 / 472913 : ℝ) * b + (651250 / 472913 : ℝ) * m + (-1441500 / 472913 : ℝ))
    (hq2 : 0 ≤ (2178700 / 472913 : ℝ) * a + (-1199250 / 472913 : ℝ) * b + (-1288750 / 472913 : ℝ) * m + (-489725 / 472913 : ℝ))
    (hq3 : 0 ≤ (-3088200 / 472913 : ℝ) * a + (289750 / 472913 : ℝ) * b + (-762500 / 472913 : ℝ) * m + (1872138 / 472913 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-9500 / 67559 : ℝ) * a + (-9500 / 67559 : ℝ) * b + (25000 / 67559 : ℝ) * m + (9500 / 67559 : ℝ), (-3154700 / 472913 : ℝ) * a + (223250 / 472913 : ℝ) * b + (-587500 / 472913 : ℝ) * m + (1938638 / 472913 : ℝ), (-9500 / 67559 : ℝ) * a + (-9500 / 67559 : ℝ) * b + (25000 / 67559 : ℝ) * m + (9500 / 67559 : ℝ), (-9500 / 67559 : ℝ) * a + (-9500 / 67559 : ℝ) * b + (25000 / 67559 : ℝ) * m + (9500 / 67559 : ℝ), (-9500 / 67559 : ℝ) * a + (-9500 / 67559 : ℝ) * b + (25000 / 67559 : ℝ) * m + (9500 / 67559 : ℝ), (2112200 / 472913 : ℝ) * a + (-1265750 / 472913 : ℝ) * b + (-1113750 / 472913 : ℝ) * m + (-423225 / 472913 : ℝ), (1375000 / 472913 : ℝ) * a + (1375000 / 472913 : ℝ) * b + (826250 / 472913 : ℝ) * m + (-1375000 / 472913 : ℝ), (-9500 / 67559 : ℝ) * a + (-9500 / 67559 : ℝ) * b + (25000 / 67559 : ℝ) * m + (9500 / 67559 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra8 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ))
    (hq1 : 0 ≤ (-468600 / 116957 : ℝ) * a + (-152500 / 116957 : ℝ) * b + (-152500 / 116957 : ℝ) * m + (354804 / 116957 : ℝ))
    (hq2 : 0 ≤ (6150 / 116957 : ℝ) * a + (-3579800 / 1052613 : ℝ) * b + (-72875 / 116957 : ℝ) * m + (139256 / 116957 : ℝ))
    (hq3 : 0 ≤ (-277550 / 116957 : ℝ) * a + (-1707700 / 1052613 : ℝ) * b + (-514625 / 116957 : ℝ) * m + (362897 / 116957 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-376100 / 116957 : ℝ) * a + (-60000 / 116957 : ℝ) * b + (-60000 / 116957 : ℝ) * m + (262304 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (98650 / 116957 : ℝ) * a + (-2747300 / 1052613 : ℝ) * b + (19625 / 116957 : ℝ) * m + (46756 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (-185050 / 116957 : ℝ) * a + (-875200 / 1052613 : ℝ) * b + (-422125 / 116957 : ℝ) * m + (270397 / 116957 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra9 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ))
    (hq1 : 0 ≤ (-288300 / 72703 : ℝ) * a + (-288300 / 72703 : ℝ) * b + (-130250 / 72703 : ℝ) * m + (288300 / 72703 : ℝ))
    (hq2 : 0 ≤ (-49850 / 22127 : ℝ) * a + (-29700 / 3161 : ℝ) * b + (-128875 / 22127 : ℝ) * m + (128875 / 22127 : ℝ))
    (hq3 : 0 ≤ (-55350 / 508921 : ℝ) * a + (511400 / 72703 : ℝ) * b + (655875 / 508921 : ℝ) * m + (-1253304 / 508921 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-230800 / 72703 : ℝ) * a + (-230800 / 72703 : ℝ) * b + (-72750 / 72703 : ℝ) * m + (230800 / 72703 : ℝ), (347150 / 508921 : ℝ) * a + (568900 / 72703 : ℝ) * b + (1058375 / 508921 : ℝ) * m + (-1655804 / 508921 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (-32350 / 22127 : ℝ) * a + (-27200 / 3161 : ℝ) * b + (-111375 / 22127 : ℝ) * m + (111375 / 22127 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (20000 / 3161 : ℝ) * a + (20000 / 3161 : ℝ) * b + (20000 / 3161 : ℝ) * m + (-20000 / 3161 : ℝ))
    (hq1 : 0 ≤ (-68000 / 9483 : ℝ) * a + (-295900 / 85347 : ℝ) * b + (-68000 / 9483 : ℝ) * m + (68000 / 9483 : ℝ))
    (hq2 : 0 ≤ (111020 / 9483 : ℝ) * a + (683080 / 85347 : ℝ) * b + (205850 / 9483 : ℝ) * m + (-725794 / 47415 : ℝ))
    (hq3 : 0 ≤ (-34340 / 3161 : ℝ) * a + (-34340 / 3161 : ℝ) * b + (-65950 / 3161 : ℝ) * m + (244403 / 15805 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-60500 / 9483 : ℝ) * a + (-228400 / 85347 : ℝ) * b + (-60500 / 9483 : ℝ) * m + (60500 / 9483 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (118520 / 9483 : ℝ) * a + (750580 / 85347 : ℝ) * b + (213350 / 9483 : ℝ) * m + (-763294 / 47415 : ℝ), (-31840 / 3161 : ℝ) * a + (-31840 / 3161 : ℝ) * b + (-63450 / 3161 : ℝ) * m + (231903 / 15805 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ), (2500 / 3161 : ℝ) * a + (2500 / 3161 : ℝ) * b + (2500 / 3161 : ℝ) * m + (-2500 / 3161 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
theorem tetra11 (a b m : ℝ)
    (hq0 : 0 ≤ (-380000 / 362221 : ℝ) * a + (1000000 / 362221 : ℝ) * b + (-380000 / 362221 : ℝ) * m + (380000 / 362221 : ℝ))
    (hq1 : 0 ≤ (3060000 / 362221 : ℝ) * a + (1479500 / 362221 : ℝ) * b + (3060000 / 362221 : ℝ) * m + (-3060000 / 362221 : ℝ))
    (hq2 : 0 ≤ (-3332460 / 362221 : ℝ) * a + (-762500 / 362221 : ℝ) * b + (289750 / 362221 : ℝ) * m + (10142322 / 1811105 : ℝ))
    (hq3 : 0 ≤ (652460 / 362221 : ℝ) * a + (-1717000 / 362221 : ℝ) * b + (-2969750 / 362221 : ℝ) * m + (5068783 / 1811105 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by
  simp only [vertices]
  refine ⟨![(-47500 / 362221 : ℝ) * a + (125000 / 362221 : ℝ) * b + (-47500 / 362221 : ℝ) * m + (47500 / 362221 : ℝ), (-47500 / 362221 : ℝ) * a + (125000 / 362221 : ℝ) * b + (-47500 / 362221 : ℝ) * m + (47500 / 362221 : ℝ), (-3379960 / 362221 : ℝ) * a + (-637500 / 362221 : ℝ) * b + (242250 / 362221 : ℝ) * m + (10379822 / 1811105 : ℝ), (604960 / 362221 : ℝ) * a + (-1592000 / 362221 : ℝ) * b + (-3017250 / 362221 : ℝ) * m + (5306283 / 1811105 : ℝ), (3012500 / 362221 : ℝ) * a + (1604500 / 362221 : ℝ) * b + (3012500 / 362221 : ℝ) * m + (-3012500 / 362221 : ℝ), (-47500 / 362221 : ℝ) * a + (125000 / 362221 : ℝ) * b + (-47500 / 362221 : ℝ) * m + (47500 / 362221 : ℝ), (-47500 / 362221 : ℝ) * a + (125000 / 362221 : ℝ) * b + (-47500 / 362221 : ℝ) * m + (47500 / 362221 : ℝ), (-47500 / 362221 : ℝ) * a + (125000 / 362221 : ℝ) * b + (-47500 / 362221 : ℝ) * m + (47500 / 362221 : ℝ)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;> linarith only [hq0, hq1, hq2, hq3]
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring
  · norm_num [Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell0
