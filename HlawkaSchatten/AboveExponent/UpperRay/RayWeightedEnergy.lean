/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.RayWeightedSquares
/-! # Original Q1 length-weighted payment of all six actual pair errors -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Geometry

theorem ray_weighted_pair_sums (n k Delta R : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ) (l : ℝ)
    (hn : ∀ i, 0 < n i) (hk : ∀ i, 0 ≤ k i)
    (hbudget : ∀ i, k i * (n (projectionNext i) + n (projectionPrev i)) ≤ (143 / 500 : ℝ))
    (hsum : ∀ i, Z i (projectionNext i) + Z i (projectionPrev i) =
      Delta (projectionNext i) + l * R (projectionNext i) +
        Delta (projectionPrev i) - l * R (projectionPrev i)) :
    (∑ i, k i * (Z i (projectionNext i) + Z i (projectionPrev i)) ^ 2 / 2) ≤
      (143 / 500 : ℝ) * ∑ i, (Delta i ^ 2 + l ^ 2 * R i ^ 2) / n i := by
  calc
    _ ≤ ∑ i, (143 / 1000 : ℝ) *
        ((Delta (projectionNext i) + l * R (projectionNext i)) ^ 2 / n (projectionNext i) +
          (Delta (projectionPrev i) - l * R (projectionPrev i)) ^ 2 / n (projectionPrev i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hsum i]
      convert! ray_pair_sum_square (hn _) (hn _) (hk i) (hbudget i)
        (Delta (projectionNext i) + l * R (projectionNext i))
        (Delta (projectionPrev i) - l * R (projectionPrev i)) using 1 <;> ring
    _ = _ := by
      simp [Fin.sum_univ_three, projectionNext, projectionPrev]
      ring

theorem ray_weighted_pair_differences (k R W : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (gamma : ℝ) (hk : ∀ i, k i ≤ (49 / 250 : ℝ))
    (hdiff : ∀ i, Z i (projectionNext i) - Z i (projectionPrev i) =
      W (projectionNext i) - W (projectionPrev i) - 2 * R i) :
    (∑ i, k i * (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2) ≤
      (39 / 100 : ℝ) * (∑ i, (W i - gamma) ^ 2) +
        (80833 / 50000 : ℝ) * ∑ i, R i ^ 2 := by
  have hp (i : Fin 3) : k i * (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2 ≤
      (13 / 100 : ℝ) * (W (projectionNext i) - W (projectionPrev i)) ^ 2 +
        (80833 / 50000 : ℝ) * R i ^ 2 := by
    rw [hdiff i]
    exact ray_pair_difference_square (hk i) _ _
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hp i)
  have he : (∑ i, ((13 / 100 : ℝ) * (W (projectionNext i) - W (projectionPrev i)) ^ 2 +
      (80833 / 50000 : ℝ) * R i ^ 2)) =
      (13 / 100 : ℝ) * (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) +
        (80833 / 50000 : ℝ) * ∑ i, R i ^ 2 := by
    simp only [Fin.sum_univ_three]
    ring
  rw [he] at h
  have hW := mul_le_mul_of_nonneg_left (projection_total_difference_le W gamma)
    (by norm_num : (0 : ℝ) ≤ 13 / 100)
  linarith only [h, hW]

theorem ray_weighted_energy (n k Delta R W : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (l gamma : ℝ) (hn : ∀ i, 0 < n i) (hn1 : ∀ i, n i ≤ 1)
    (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ (49 / 250 : ℝ))
    (hbudget : ∀ i, k i * (n (projectionNext i) + n (projectionPrev i)) ≤ (143 / 500 : ℝ))
    (hl0 : 0 ≤ l) (hl1 : l ≤ (13 / 10 : ℝ))
    (hsum : ∀ i, Z i (projectionNext i) + Z i (projectionPrev i) =
      Delta (projectionNext i) + l * R (projectionNext i) +
        Delta (projectionPrev i) - l * R (projectionPrev i))
    (hdiff : ∀ i, Z i (projectionNext i) - Z i (projectionPrev i) =
      W (projectionNext i) - W (projectionPrev i) - 2 * R i) :
    (∑ i, k i * (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) ≤
      (∑ i, ((143 / 500 : ℝ) * Delta i ^ 2 + (21 / 10 : ℝ) * R i ^ 2) / n i) +
        (39 / 100 : ℝ) * ∑ i, (W i - gamma) ^ 2 := by
  have hp := ray_weighted_pair_sums n k Delta R Z l hn hk0 hbudget hsum
  have hm := ray_weighted_pair_differences k R W Z gamma hk1 hdiff
  have hskew := Finset.sum_le_sum (s := Finset.univ)
    (fun i hi => ray_skew_mass_reserve (hn i) (hn1 i) hl0 hl1 (R i))
  have hbudgetRows : (143 / 500 : ℝ) * (∑ i, (Delta i ^ 2 + l ^ 2 * R i ^ 2) / n i) +
      (80833 / 50000 : ℝ) * (∑ i, R i ^ 2) ≤
        ∑ i, ((143 / 500 : ℝ) * Delta i ^ 2 + (21 / 10 : ℝ) * R i ^ 2) / n i := by
    calc
      _ = (∑ i, (143 / 500 : ℝ) * Delta i ^ 2 / n i) +
          ∑ i, ((143 / 500 : ℝ) * l ^ 2 * R i ^ 2 / n i + (80833 / 50000 : ℝ) * R i ^ 2) := by
        simp only [Fin.sum_univ_three]
        ring
      _ ≤ (∑ i, (143 / 500 : ℝ) * Delta i ^ 2 / n i) +
          ∑ i, (21 / 10 : ℝ) * R i ^ 2 / n i := add_le_add le_rfl hskew
      _ = _ := by
        simp only [Fin.sum_univ_three]
        ring
  have he : (∑ i, k i * (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) =
      (∑ i, k i * (Z i (projectionNext i) + Z i (projectionPrev i)) ^ 2 / 2) +
        ∑ i, k i * (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2 := by
    simp only [Fin.sum_univ_three]
    ring
  rw [he]
  linarith only [hp, hm, hbudgetRows]

end HlawkaSchatten.AboveExponent.UpperRay
