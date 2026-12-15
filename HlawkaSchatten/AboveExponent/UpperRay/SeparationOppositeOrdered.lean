/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeUpper
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeLower
/-! # Actual opposite-heavy exclusion on the whole closed upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_opposite_ordered_impossible {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ))
    (horder : -X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m) : False := by
  let t := -X.pairUnit (projectionPrev k) m / X.pairUnit (projectionNext k) m
  let H := (13 / 4 : ℝ) / (p - 1)
  let a := lpNorm p (X.inputs (projectionNext k))
  let b := lpNorm p (X.inputs (projectionPrev k))
  let V := a + b
  have hframe := separation_opposite_ordered_frame hp X k m hplus hminus horder
  have ht0 : (69 / 100 : ℝ) ≤ t := hframe.2.1
  have ht1 : t ≤ 1 := hframe.2.2.1
  have ht : 0 ≤ t := by linarith only [ht0]
  have hH := upper_ray_H_parameters hp
  have ha0 : (21 / 100 : ℝ) < a := actual_upper_ray_input_gt_021 hp X _
  have hb0 : (21 / 100 : ℝ) < b := actual_upper_ray_input_gt_021 hp X _
  have ha1 : a ≤ 1 := X.input_le_one _
  have hb1 : b ≤ 1 := X.input_le_one _
  by_cases hV : V ≤ (27 / 20 : ℝ)
  · have hab : (21 / 100 : ℝ) * a ≤ b := by linarith only [ha1, hb0]
    have hba : (21 / 100 : ℝ) * b ≤ a := by linarith only [hb1, ha0]
    have hu := separation_opposite_actual_upper hp X k m hplus hminus horder
      (by norm_num : (0 : ℝ) ≤ 21 / 100) (by norm_num : (21 / 100 : ℝ) < 1) hab hba
    have hl := separation_opposite_small_actual_lower hp X k ht ht1
    have hg := separation_opposite_small_positive hH.1.le hH.2 ht0 ht1
    have hU := separation_holder_chord_nonneg ht (by norm_num : (0 : ℝ) ≤ 21 / 100) hH.1.le hH.2
    have hm := mul_le_mul_of_nonneg_right hV hU
    change _ ≤ V * (1 - H + H * separationHolderU0 t (21 / 100 : ℝ)) at hu
    change 0 < separationOppositeSmallGap t H at hg
    dsimp only [separationOppositeSmallGap] at hg
    change _ ≤ _ + t * _ at hl
    linarith only [hu, hl, hg, hm]
  · have hV0 : (27 / 20 : ℝ) ≤ V := le_of_not_ge hV
    have hV1 : V ≤ 2 := by dsimp only [V]; linarith only [ha1, hb1]
    have hab : (7 / 20 : ℝ) * a ≤ b := by
      dsimp only [V] at hV0
      linarith only [ha1, hb1, hV0]
    have hba : (7 / 20 : ℝ) * b ≤ a := by
      dsimp only [V] at hV0
      linarith only [ha1, hb1, hV0]
    have hu := separation_opposite_actual_upper hp X k m hplus hminus horder
      (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num : (7 / 20 : ℝ) < 1) hab hba
    have hl := separation_opposite_large_actual_lower hp X k ht ht1
    have hg := separation_opposite_large_lower_strict
      (n := lpNorm p (X.inputs k)) hH.1.le hH.2 ht0 ht1 hV0 hV1
    change _ ≤ V * (1 - H + H * separationHolderU0 t (7 / 20 : ℝ)) at hu
    change separationOppositeLower t V (lpNorm p (X.inputs k)) H ≤ _ at hl
    linarith only [hu, hl, hg]

end HlawkaSchatten.AboveExponent.UpperRay
