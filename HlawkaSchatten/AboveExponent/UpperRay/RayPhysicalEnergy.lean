/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.RayWeightedEnergy
/-! # Original Q1 weighted contraction in the actual input/total/pair error coordinates -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Geometry

theorem ray_physical_energy (x : Fin 3 → Fin 3 → ℝ) (n k inputEnergy : Fin 3 → ℝ)
    (totalEnergy gamma : ℝ) {u d tau r a : ℝ}
    (hd : d = tau * u) (htau : tau + 2 * r = 1)
    (ht0 : (7 / 10 : ℝ) ≤ tau) (ht1 : tau ≤ 1)
    (hn : ∀ i, 0 < n i) (hn1 : ∀ i, n i ≤ 1)
    (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ (49 / 250 : ℝ))
    (hbudget : ∀ i, k i * (n (projectionNext i) + n (projectionPrev i)) ≤ (143 / 500 : ℝ))
    (hinput : ∀ i,
      ((169 / 500 : ℝ) * (projectionInputError x n u d i i) ^ 2 +
        (21 / 20 : ℝ) * ((projectionInputError x n u d i (projectionNext i)) ^ 2 +
          (projectionInputError x n u d i (projectionPrev i)) ^ 2)) / n i ≤ inputEnergy i)
    (htotal : (39 / 100 : ℝ) * (∑ m, (projectionTotalError x a m - gamma) ^ 2) ≤ totalEnergy) :
    (∑ i, k i * ((projectionPairError x r i (projectionNext i)) ^ 2 +
      (projectionPairError x r i (projectionPrev i)) ^ 2)) ≤ (∑ i, inputEnergy i) + totalEnergy := by
  let E := projectionInputError x n u d
  let W := projectionTotalError x a
  let Z := projectionPairError x r
  let Delta := fun i => projectionDiag tau (E i) i
  let R := fun i => projectionSkew (E i) i
  have hrow (i : Fin 3) :
      ((143 / 500 : ℝ) * Delta i ^ 2 + (21 / 10 : ℝ) * R i ^ 2) / n i ≤ inputEnergy i := by
    have h := div_le_div_of_nonneg_right
      (ray_row_projection_reserve (by linarith only [ht0]) ht1 (E i) i) (hn i).le
    exact h.trans (hinput i)
  have hs (i : Fin 3) : Z i (projectionNext i) + Z i (projectionPrev i) =
      Delta (projectionNext i) + (1 + 2 * r) * R (projectionNext i) +
        Delta (projectionPrev i) - (1 + 2 * r) * R (projectionPrev i) :=
    (projection_pair_identities x n hd htau a i).1
  have hdif (i : Fin 3) : Z i (projectionNext i) - Z i (projectionPrev i) =
      W (projectionNext i) - W (projectionPrev i) - 2 * R i :=
    (projection_pair_identities x n hd htau a i).2
  have hl0 : 0 ≤ 1 + 2 * r := by linarith only [htau, ht1]
  have hl1 : 1 + 2 * r ≤ (13 / 10 : ℝ) := by linarith only [htau, ht0]
  have he := ray_weighted_energy n k Delta R W Z (1 + 2 * r) gamma
    hn hn1 hk0 hk1 hbudget hl0 hl1 hs hdif
  have hrows := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hrow i)
  exact he.trans (add_le_add hrows htotal)

end HlawkaSchatten.AboveExponent.UpperRay
