/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeConvex
/-! # Original opposite-sign comparisons on their full closed scalar rectangles -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem separation_opposite_small_left {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeSmallGap (69 / 100 : ℝ) H := by
  have hc := separation_holder_endpoint_0
  have hm := mul_nonneg hH0 (sub_nonneg.mpr hc)
  dsimp only [separationOppositeSmallGap]
  nlinarith only [hm, hH0, hH1]

theorem separation_opposite_small_right {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 < separationOppositeSmallGap 1 H := by
  have hc := separation_holder_endpoint_2
  norm_num only [div_one] at hc
  have hm := mul_nonneg hH0 (sub_nonneg.mpr hc)
  dsimp only [separationOppositeSmallGap]
  nlinarith only [hm, hH0, hH1]

theorem separation_opposite_small_positive {t H : ℝ}
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < separationOppositeSmallGap t H := by
  have hc := separation_opposite_small_concave hH0
  exact (lt_min (separation_opposite_small_left hH0 hH1)
    (separation_opposite_small_right hH0 hH1)).trans_le
      (hc.min_le_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 69 / 100)
        (by norm_num : (0 : ℝ) ≤ 1) ⟨ht0, ht1⟩)

/-- An upper enclosure for U is used in the negative contribution, with all signs discharged. -/
theorem separation_opposite_large_of_upper {t V U H : ℝ}
    (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hU : separationHolderU0 t (7 / 20 : ℝ) ≤ U)
    (hpoly : 0 < separationOppositeLargePolynomial t V U H) :
    0 < separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H := by
  let B := ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)) +
    2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hH]
  have hm := mul_nonneg (mul_nonneg (mul_nonneg hV hB) hH) (sub_nonneg.mpr hU)
  have he : separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H =
      separationOppositeLargePolynomial t V U H + V * B * H *
        (U - separationHolderU0 t (7 / 20 : ℝ)) := by
    dsimp only [separationOppositeLargePolynomial, B]
    ring
  rw [he]
  linarith only [hpoly, hm]

theorem separation_opposite_large_left {V H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hV0 : (27 / 20 : ℝ) ≤ V) (hV1 : V ≤ 2) :
    0 < separationOppositeLargePolynomial (69 / 100 : ℝ) V
      (separationHolderU0 (69 / 100 : ℝ) (7 / 20 : ℝ)) H := by
  have hl := separation_opposite_large_of_upper (by norm_num : (0 : ℝ) ≤ 27 / 20) hH0
    separation_holder_endpoint_1 (separation_original_large_00 hH0 hH1)
  have hr := separation_opposite_large_of_upper (by norm_num : (0 : ℝ) ≤ 2) hH0
    separation_holder_endpoint_1 (by simpa only [div_one] using separation_original_large_01 hH0 hH1)
  have hc := separation_opposite_large_V_concave (69 / 100 : ℝ) H
  exact (lt_min hl hr).trans_le (hc.min_le_of_mem_Icc (mem_univ _) (mem_univ _) ⟨hV0, hV1⟩)

theorem separation_opposite_large_right {V H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hV0 : (27 / 20 : ℝ) ≤ V) (hV1 : V ≤ 2) :
    0 < separationOppositeLargePolynomial 1 V
      (separationHolderU0 1 (7 / 20 : ℝ)) H := by
  have hU : separationHolderU0 1 (7 / 20 : ℝ) ≤ (478341101 / 500000000 : ℝ) := by
    simpa only [div_one] using separation_holder_endpoint_3
  have hl := separation_opposite_large_of_upper (by norm_num : (0 : ℝ) ≤ 27 / 20) hH0 hU
    (by simpa only [div_one] using separation_original_large_10 hH0 hH1)
  have hr := separation_opposite_large_of_upper (by norm_num : (0 : ℝ) ≤ 2) hH0 hU
    (by simpa only [div_one] using separation_original_large_11 hH0 hH1)
  have hc := separation_opposite_large_V_concave 1 H
  exact (lt_min hl hr).trans_le (hc.min_le_of_mem_Icc (mem_univ _) (mem_univ _) ⟨hV0, hV1⟩)

theorem separation_opposite_large_positive {t V H : ℝ}
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hV0 : (27 / 20 : ℝ) ≤ V) (hV1 : V ≤ 2) :
    0 < separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H := by
  have hc := separation_opposite_large_t_concave (by linarith only [hV0]) hH0 hH1
  exact (lt_min (separation_opposite_large_left hH0 hH1 hV0 hV1)
    (separation_opposite_large_right hH0 hH1 hV0 hV1)).trans_le
      (hc.min_le_of_mem_Icc (by norm_num : (0 : ℝ) ≤ 69 / 100)
        (by norm_num : (0 : ℝ) ≤ 1) ⟨ht0, ht1⟩)

end HlawkaSchatten.AboveExponent.UpperRay
