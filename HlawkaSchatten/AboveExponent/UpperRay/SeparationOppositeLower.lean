/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeMinimum
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPairFloor
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationLengthReserve
/-! # Original opposite lower bounds from the SAME actual triangle excess -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem separation_pair_length_ge057 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    (57 / 100 : ℝ) ≤ lpNorm p (stationarityPair X.inputs i) := by
  have h := actual_upper_ray_pair_length_floor10 hp X i
  have hs := actual_upper_ray_sum_gt hp X
  linarith only [h, hs]

theorem separation_opposite_second_sum {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k : Fin 3) :
    let H := (13 / 4 : ℝ) / (p - 1)
    let sig := (361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)
    let V := lpNorm p (X.inputs (projectionNext k)) + lpNorm p (X.inputs (projectionPrev k))
    V + 2 * sig * (V - 1) - 2 * (1 - sig) * lpNorm p (X.inputs k) ≤
      lpNorm p (stationarityPair X.inputs (projectionNext k)) +
        lpNorm p (stationarityPair X.inputs (projectionPrev k)) := by
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  let n := lpNorm p (X.inputs k)
  let a := lpNorm p (X.inputs (projectionNext k))
  let b := lpNorm p (X.inputs (projectionPrev k))
  let sig := (361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - (13 / 4 : ℝ) / (p - 1))
  have hS : S = a + b + n := by
    fin_cases k <;> simp [S, a, b, n, inputSizeSum, projectionNext, projectionPrev] <;> ring
  have hNN : projectionNext (projectionNext k) = projectionPrev k := by fin_cases k <;> rfl
  have hPN : projectionPrev (projectionNext k) = k := by fin_cases k <;> rfl
  have hNP : projectionNext (projectionPrev k) = k := by fin_cases k <;> rfl
  have hPP : projectionPrev (projectionPrev k) = projectionNext k := by fin_cases k <;> rfl
  have hi := actual_upper_ray_pair_floor hp X (projectionNext k)
  have hj := actual_upper_ray_pair_floor hp X (projectionPrev k)
  rw [hNN, hPN] at hi
  rw [hNP, hPP] at hj
  have hid : b - n ≤ max (1 - a) |b - n| := (le_abs_self _).trans (le_max_right _ _)
  have hjd0 : -(n - a) ≤ max (1 - b) |n - a| := (neg_le_abs _).trans (le_max_right _ _)
  have hjd : a - n ≤ max (1 - b) |n - a| := by linarith only [hjd0]
  have hs0 : 0 ≤ S - 1 := by dsimp only [S]; linarith only [actual_upper_ray_sum_gt hp X]
  have hsig : sig ≤ 1 - sharpReciprocal p := by
    dsimp only [sig]
    linarith only [sharp_upper_ray_reciprocal_H hp]
  have hm := mul_le_mul_of_nonneg_right hsig hs0
  change (a + b) + 2 * sig * (a + b - 1) - 2 * (1 - sig) * n ≤ _
  change (1 - sharpReciprocal p) * (S - 1) + max (1 - a) |b - n| ≤ _ at hi
  change (1 - sharpReciprocal p) * (S - 1) + max (1 - b) |n - a| ≤ _ at hj
  rw [hS] at hi hj hm
  nlinarith only [hi, hj, hid, hjd, hm]

theorem separation_opposite_small_actual_lower {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k : Fin 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let H := (13 / 4 : ℝ) / (p - 1)
    t * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H))) +
      (1 - t) * (57 / 100 : ℝ) ≤
        lpNorm p (stationarityPair X.inputs (projectionNext k)) +
          t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) := by
  have hsum := separation_actual_pair_sum hp X k
  have hn := actual_upper_ray_input_gt_021 hp X k
  have hH := upper_ray_H_parameters hp
  have hE : 0 ≤ (447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (13 / 4 : ℝ) / (p - 1)) := by
    linarith only [hH.2]
  have hnE := mul_nonneg hE (sub_nonneg.mpr hn.le)
  have hs : (7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - (13 / 4 : ℝ) / (p - 1)) +
      (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - (13 / 4 : ℝ) / (p - 1))) ≤
      lpNorm p (stationarityPair X.inputs (projectionNext k)) +
        lpNorm p (stationarityPair X.inputs (projectionPrev k)) := by
    nlinarith only [hsum, hnE]
  have hw := mul_le_mul_of_nonneg_left hs ht0
  have hf := mul_le_mul_of_nonneg_left (separation_pair_length_ge057 hp X (projectionNext k))
    (sub_nonneg.mpr ht1)
  dsimp only
  nlinarith only [hw, hf]

theorem separation_opposite_large_actual_lower {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k : Fin 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    separationOppositeLower t
      (lpNorm p (X.inputs (projectionNext k)) + lpNorm p (X.inputs (projectionPrev k)))
      (lpNorm p (X.inputs k)) ((13 / 4 : ℝ) / (p - 1)) ≤
        lpNorm p (stationarityPair X.inputs (projectionNext k)) +
          t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) := by
  have hsum := max_le (separation_actual_pair_sum hp X k) (separation_opposite_second_sum hp X k)
  have hw := mul_le_mul_of_nonneg_left hsum ht0
  have hS : inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) =
      lpNorm p (X.inputs (projectionNext k)) + lpNorm p (X.inputs (projectionPrev k)) +
        lpNorm p (X.inputs k) := by
    fin_cases k <;> simp [inputSizeSum, projectionNext, projectionPrev] <;> ring
  have hf0 := actual_upper_ray_pair_length_floor10 hp X (projectionNext k)
  rw [hS] at hf0
  have hf := mul_le_mul_of_nonneg_left hf0 (sub_nonneg.mpr ht1)
  dsimp only [separationOppositeLower]
  nlinarith only [hw, hf]

end HlawkaSchatten.AboveExponent.UpperRay
