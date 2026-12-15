/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameScalar
public import HlawkaSchatten.AboveExponent.UpperRay.ActualQ3FinalLengths
/-! # Original Q4 actual pair floor and exact weighted objective reserve -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The original piecewise floor is paid at every ACTUAL pair/other-member combination. -/
theorem separation_actual_pair_floor {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i k : Fin 3) (hki : k ≠ i) :
    separationSameFloor (lpNorm p (X.inputs k)) ≤ lpNorm p (stationarityPair X.inputs i) := by
  by_cases hk : lpNorm p (X.inputs k) ≤ (47 / 100 : ℝ)
  · simp only [separationSameFloor, if_pos hk]
    have h := actual_upper_ray_pair_length_floor10 hp X i
    have hS := actual_upper_ray_sum_gt hp X
    linarith only [h, hS]
  · simp only [separationSameFloor, if_neg hk]
    exact actual_upper_ray_pair_relative_chord hp X i k hki (le_of_not_ge hk)

/-- The selected pair retains its floor; the complete two-pair sum retains every original gain. -/
theorem separation_weighted_pair_lower {Pi Pj L F t : ℝ}
    (hsum : L ≤ Pi + Pj) (hfloor : F ≤ Pi) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * L + (1 - t) * F ≤ Pi + t * Pj := by
  have hs := mul_le_mul_of_nonneg_left hsum ht0
  have hf := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr ht1)
  nlinarith only [hs, hf]

/-- Exact original h/H normalization, proved without taking a limit or dividing by a zero endpoint. -/
theorem separation_actual_H_normalization {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (13 / 4 : ℝ) * ((17 / 4 : ℝ) / p) / ((17 / 4 : ℝ) - (17 / 4 : ℝ) / p) =
      (13 / 4 : ℝ) / (p - 1) := by
  let h := (17 / 4 : ℝ) / p
  have hh := upperRay_h_parameters hp
  have hs : p - 1 ≠ 0 := by linarith only [hp]
  have he : (17 / 4 : ℝ) - h = h * (p - 1) := by
    nlinarith only [hh.2.2]
  change (13 / 4 : ℝ) * h / ((17 / 4 : ℝ) - h) = _
  rw [he]
  have hhne : h ≠ 0 := hh.1.ne'
  apply (div_eq_div_iff (mul_ne_zero hhne hs) hs).2
  ring

end HlawkaSchatten.AboveExponent.UpperRay
