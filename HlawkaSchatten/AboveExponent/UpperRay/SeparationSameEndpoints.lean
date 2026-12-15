/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameGap
/-! # Original Q4 nine gap endpoints and continuous t-branch extension -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem separation_same_gap_corner_00 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (21 / 100 : ℝ) (57 / 100 : ℝ) ((69 / 100 : ℝ)) ((1 / 1 : ℝ)) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ))) hh0 hh1 (by norm_num)
  · exact separation_f_left
  · exact separation_same_polynomial_00 hh0 hh1

theorem separation_same_gap_corner_01 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (21 / 100 : ℝ) (57 / 100 : ℝ) ((69 / 100 : ℝ) + (2553 / 12500 : ℝ) * h ^ 1) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ) + (-61 / 500 : ℝ) * h ^ 1)) hh0 hh1 (by norm_num)
  · convert! separation_f_middle hh0 hh1 using 1 <;> norm_num <;> ring
  · exact separation_same_polynomial_01 hh0 hh1

theorem separation_same_gap_corner_02 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (21 / 100 : ℝ) (57 / 100 : ℝ) ((1 / 1 : ℝ)) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((0 : ℝ))) hh0 hh1 (by norm_num)
  · norm_num [separationF]
  · exact separation_same_polynomial_02 hh0 hh1

theorem separation_same_gap_corner_10 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (47 / 100 : ℝ) (57 / 100 : ℝ) ((69 / 100 : ℝ)) ((1 / 1 : ℝ)) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ))) hh0 hh1 (by norm_num)
  · exact separation_f_left
  · exact separation_same_polynomial_10 hh0 hh1

theorem separation_same_gap_corner_11 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (47 / 100 : ℝ) (57 / 100 : ℝ) ((69 / 100 : ℝ) + (2553 / 12500 : ℝ) * h ^ 1) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ) + (-61 / 500 : ℝ) * h ^ 1)) hh0 hh1 (by norm_num)
  · convert! separation_f_middle hh0 hh1 using 1 <;> norm_num <;> ring
  · exact separation_same_polynomial_11 hh0 hh1

theorem separation_same_gap_corner_12 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (47 / 100 : ℝ) (57 / 100 : ℝ) ((1 / 1 : ℝ)) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((0 : ℝ))) hh0 hh1 (by norm_num)
  · norm_num [separationF]
  · exact separation_same_polynomial_12 hh0 hh1

theorem separation_same_gap_corner_20 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (1 / 1 : ℝ) (24 / 25 : ℝ) ((69 / 100 : ℝ)) ((1 / 1 : ℝ)) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ))) hh0 hh1 (by norm_num)
  · exact separation_f_left
  · exact separation_same_polynomial_20 hh0 hh1

theorem separation_same_gap_corner_21 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (1 / 1 : ℝ) (24 / 25 : ℝ) ((69 / 100 : ℝ) + (2553 / 12500 : ℝ) * h ^ 1) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((43 / 200 : ℝ) + (-61 / 500 : ℝ) * h ^ 1)) hh0 hh1 (by norm_num)
  · convert! separation_f_middle hh0 hh1 using 1 <;> norm_num <;> ring
  · exact separation_same_polynomial_21 hh0 hh1

theorem separation_same_gap_corner_22 {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < separationSameGap h (1 / 1 : ℝ) (24 / 25 : ℝ) ((1 / 1 : ℝ)) ((1 / 1 : ℝ) + (37 / 125 : ℝ) * h ^ 1) := by
  apply separation_same_gap_of_polynomial (f := ((0 : ℝ))) hh0 hh1 (by norm_num)
  · norm_num [separationF]
  · exact separation_same_polynomial_22 hh0 hh1

/-- Three true t endpoints pay BOTH closed C branches, including h=0 and the duplicate middle join. -/
theorem separation_same_gap_t_extension {h n floor t : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hn : 0 ≤ n)
    (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hleft : 0 < separationSameGap h n floor (69 / 100 : ℝ) 1)
    (hmid : 0 < separationSameGap h n floor
      ((69 / 100 : ℝ) * (1 + (37 / 125 : ℝ) * h)) (1 + (37 / 125 : ℝ) * h))
    (hright : 0 < separationSameGap h n floor 1 (1 + (37 / 125 : ℝ) * h)) :
    0 < separationSameGap h n floor t (min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)) := by
  let tc := (69 / 100 : ℝ) * (1 + (37 / 125 : ℝ) * h)
  have htc0 : 0 ≤ tc := by dsimp only [tc]; positivity
  have htc1 : tc ≤ 1 := by dsimp only [tc]; linarith only [hh1]
  by_cases hbranch : t ≤ tc
  · have hc := separation_same_gap_branch_concave hh0 hh1 hn floor (100 / 69 : ℝ) 0
    have hl : 0 < separationSameGap h n floor (69 / 100 : ℝ) ((100 / 69 : ℝ) * (69 / 100 : ℝ) + 0) := by
      convert! hleft using 1 <;> norm_num
    have hm : 0 < separationSameGap h n floor tc ((100 / 69 : ℝ) * tc + 0) := by
      have he : (100 / 69 : ℝ) * tc + 0 = 1 + (37 / 125 : ℝ) * h := by dsimp only [tc]; ring
      rw [he]
      exact hmid
    have hmin := hc.min_le_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 69 / 100) htc0 ⟨ht0, hbranch⟩
    have hg := (lt_min hl hm).trans_le hmin
    have hC : t / (69 / 100 : ℝ) ≤ 1 + (37 / 125 : ℝ) * h := by
      dsimp only [tc] at hbranch
      norm_num
      nlinarith only [hbranch]
    have he : t / (69 / 100 : ℝ) = (100 / 69 : ℝ) * t + 0 := by ring
    rw [min_eq_left hC, he]
    exact hg
  · have hc := separation_same_gap_branch_concave hh0 hh1 hn floor 0 (1 + (37 / 125 : ℝ) * h)
    have hl : 0 < separationSameGap h n floor tc (0 * tc + (1 + (37 / 125 : ℝ) * h)) := by
      simpa only [zero_mul, zero_add] using hmid
    have hr : 0 < separationSameGap h n floor 1 (0 * 1 + (1 + (37 / 125 : ℝ) * h)) := by
      simpa only [zero_mul, zero_add] using hright
    have hmin := hc.min_le_of_mem_Icc htc0 (by norm_num : (0 : ℝ) ≤ 1)
      ⟨le_of_not_ge hbranch, ht1⟩
    have hg := (lt_min hl hr).trans_le hmin
    have hC : 1 + (37 / 125 : ℝ) * h ≤ t / (69 / 100 : ℝ) := by
      dsimp only [tc] at hbranch
      norm_num
      nlinarith only [hbranch]
    rw [min_eq_right hC]
    simpa only [zero_mul, zero_add] using hg

theorem separation_same_gap_n_endpoint_0 {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < separationSameGap h (21 / 100 : ℝ) (57 / 100 : ℝ) t
      (min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)) := by
  apply separation_same_gap_t_extension hh0 hh1 (by norm_num) ht0 ht1
  · simpa only [div_one, pow_one] using separation_same_gap_corner_00 hh0 hh1
  · convert! separation_same_gap_corner_01 hh0 hh1 using 1 <;> norm_num <;> ring
  · simpa only [div_one, pow_one] using separation_same_gap_corner_02 hh0 hh1

theorem separation_same_gap_n_endpoint_1 {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < separationSameGap h (47 / 100 : ℝ) (57 / 100 : ℝ) t
      (min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)) := by
  apply separation_same_gap_t_extension hh0 hh1 (by norm_num) ht0 ht1
  · simpa only [div_one, pow_one] using separation_same_gap_corner_10 hh0 hh1
  · convert! separation_same_gap_corner_11 hh0 hh1 using 1 <;> norm_num <;> ring
  · simpa only [div_one, pow_one] using separation_same_gap_corner_12 hh0 hh1

theorem separation_same_gap_n_endpoint_2 {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < separationSameGap h (1 / 1 : ℝ) (24 / 25 : ℝ) t
      (min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)) := by
  apply separation_same_gap_t_extension hh0 hh1 (by norm_num) ht0 ht1
  · simpa only [div_one, pow_one] using separation_same_gap_corner_20 hh0 hh1
  · convert! separation_same_gap_corner_21 hh0 hh1 using 1 <;> norm_num <;> ring
  · simpa only [div_one, pow_one] using separation_same_gap_corner_22 hh0 hh1

end HlawkaSchatten.AboveExponent.UpperRay
