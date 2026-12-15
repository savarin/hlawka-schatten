/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.Projection
/-! # Original upper-ray length-weighted quadratic payments -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Geometry

theorem ray_weighted_two_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (x + y) ^ 2 ≤ (a + b) * (x ^ 2 / a + y ^ 2 / b) := by
  have hp : 0 ≤ (b * x - a * y) ^ 2 / (a * b) :=
    div_nonneg (sq_nonneg _) (mul_pos ha hb).le
  have he : (a + b) * (x ^ 2 / a + y ^ 2 / b) - (x + y) ^ 2 =
      (b * x - a * y) ^ 2 / (a * b) := by
    field_simp [ha.ne', hb.ne']
    <;> ring
  linarith only [hp, he]

theorem ray_pair_sum_square {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) (hbudget : k * (a + b) ≤ (143 / 500 : ℝ)) (x y : ℝ) :
    k * (x + y) ^ 2 / 2 ≤ (143 / 1000 : ℝ) * (x ^ 2 / a + y ^ 2 / b) := by
  have h := mul_le_mul_of_nonneg_left (ray_weighted_two_square ha hb x y) hk
  have hs : 0 ≤ x ^ 2 / a + y ^ 2 / b :=
    add_nonneg (div_nonneg (sq_nonneg x) ha.le) (div_nonneg (sq_nonneg y) hb.le)
  have hm := mul_le_mul_of_nonneg_right hbudget hs
  nlinarith only [h, hm]

theorem ray_row_projection_reserve {tau : ℝ} (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1)
    (e : Fin 3 → ℝ) (i : Fin 3) :
    (143 / 500 : ℝ) * (projectionDiag tau e i) ^ 2 +
      (21 / 10 : ℝ) * (projectionSkew e i) ^ 2 ≤
        (169 / 500 : ℝ) * e i ^ 2 +
          (21 / 20 : ℝ) * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
  have htprod := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have htsq : tau ^ 2 ≤ 1 := by nlinarith only [htprod, ht1]
  have hbound : 1 / (169 / 500 : ℝ) + tau ^ 2 / (2 * (21 / 20 : ℝ)) ≤ (500 / 143 : ℝ) := by
    norm_num
    nlinarith only [htsq]
  have h := projection_row_cauchy (D := (500 / 143 : ℝ)) (M := (21 / 10 : ℝ))
    (h := (0 : ℝ)) (by norm_num : (0 : ℝ) < 169 / 500)
    (by norm_num : (0 : ℝ) < 21 / 20) (by norm_num : (0 : ℝ) < 500 / 143)
    hbound (by norm_num) e i
  convert! h using 1 <;> ring

theorem ray_pair_difference_square {k : ℝ} (hk : k ≤ (49 / 250 : ℝ)) (delta R : ℝ) :
    k * (delta - 2 * R) ^ 2 / 2 ≤ (13 / 100 : ℝ) * delta ^ 2 +
      (80833 / 50000 : ℝ) * R ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg (delta - 2 * R))
  have hfixed : (49 / 500 : ℝ) * (delta - 2 * R) ^ 2 ≤
      (13 / 100 : ℝ) * delta ^ 2 + (80833 / 50000 : ℝ) * R ^ 2 := by
    nlinarith only [sq_nonneg (delta + (49 / 8 : ℝ) * R), sq_nonneg R]
  nlinarith only [hm, hfixed]

theorem ray_skew_mass_reserve {n l : ℝ} (hn : 0 < n) (hn1 : n ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ (13 / 10 : ℝ)) (R : ℝ) :
    (143 / 500 : ℝ) * l ^ 2 * R ^ 2 / n + (80833 / 50000 : ℝ) * R ^ 2 ≤
      (21 / 10 : ℝ) * R ^ 2 / n := by
  have hp := mul_nonneg hl0 (sub_nonneg.mpr hl1)
  have hs : l ^ 2 ≤ (169 / 100 : ℝ) := by nlinarith only [hp, hl1]
  have hc : (143 / 500 : ℝ) * l ^ 2 + (80833 / 50000 : ℝ) * n ≤ (21 / 10 : ℝ) := by
    nlinarith only [hs, hn1]
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg R)
  have hd := div_le_div_of_nonneg_right hm hn.le
  convert! hd using 1 <;> field_simp <;> ring

end HlawkaSchatten.AboveExponent.UpperRay
