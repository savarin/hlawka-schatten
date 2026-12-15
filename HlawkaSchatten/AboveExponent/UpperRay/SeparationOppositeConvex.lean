/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositePolynomials
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationTwoNorm
/-! # Continuous norm convexity behind the original opposite-sign comparisons -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set HlawkaSchatten.DiagonalConstruction

theorem separation_holder_norm_representation {t z : ℝ} (ht : 0 ≤ t) :
    separationHolderU0 t z =
      (((1 + z ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ)) /
        ((1 + z) * (1361 / 1000 : ℝ) ^ (4 / 13 : ℝ))) *
          lpNorm (13 / 4 : ℝ) (![1, t] : Fin 2 → ℝ) := by
  have he : lpNorm (13 / 4 : ℝ) (![1, t] : Fin 2 → ℝ) =
      (1 + t ^ (13 / 4 : ℝ)) ^ (4 / 13 : ℝ) := by
    simp [lpNorm, Fin.sum_univ_two, abs_of_nonneg ht]
  rw [he]
  unfold separationHolderU0
  rw [Real.div_rpow (by positivity) (by norm_num)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem separation_holder_nonneg {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) :
    0 ≤ separationHolderU0 t z := by
  unfold separationHolderU0
  positivity

theorem separation_holder_convex {z : ℝ} (hz : 0 ≤ z) :
    ConvexOn ℝ (Ici 0) (fun t => separationHolderU0 t z) := by
  let K := ((1 + z ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ)) /
    ((1 + z) * (1361 / 1000 : ℝ) ^ (4 / 13 : ℝ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hc := (separation_two_norm_convex (by norm_num : (1 : ℝ) ≤ 13 / 4)).2
    (mem_univ x) (mem_univ y) hu hv huv
  simp only [smul_eq_mul] at hc ⊢
  have hm := mul_le_mul_of_nonneg_left hc hK
  rw [separation_holder_norm_representation
      (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)),
    separation_holder_norm_representation hx, separation_holder_norm_representation hy]
  dsimp only [K] at hm
  nlinarith only [hm]

theorem separation_holder_chord_nonneg {t z H : ℝ}
    (ht : 0 ≤ t) (hz : 0 ≤ z) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    0 ≤ 1 - H + H * separationHolderU0 t z :=
  add_nonneg (sub_nonneg.mpr hH1) (mul_nonneg hH0 (separation_holder_nonneg ht hz))

noncomputable def separationOppositeSmallGap (t H : ℝ) : ℝ :=
  t * ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H) +
    (21 / 100 : ℝ) * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H))) +
    (1 - t) * (57 / 100 : ℝ) - (27 / 20 : ℝ) *
      (1 - H + H * separationHolderU0 t (21 / 100 : ℝ))

theorem separation_opposite_small_concave {H : ℝ} (hH : 0 ≤ H) :
    ConcaveOn ℝ (Ici 0) (fun t => separationOppositeSmallGap t H) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hc := (separation_holder_convex (by norm_num : (0 : ℝ) ≤ 21 / 100)).2 hx hy hu hv huv
  simp only [smul_eq_mul] at hc ⊢
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 20) hH)
  have hb := congrArg (fun q : ℝ => q * ((57 / 100 : ℝ) - (27 / 20 : ℝ) * (1 - H))) huv
  dsimp only [separationOppositeSmallGap]
  nlinarith only [hm, hb]

theorem separation_opposite_large_t_concave {V H : ℝ} (hV : 0 ≤ V)
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    ConcaveOn ℝ (Ici 0) (fun t =>
      separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H) := by
  let B := ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)) +
    2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))
  have hB : 0 ≤ B := by dsimp only [B]; linarith only [hH0]
  let Q := (57 / 100 : ℝ) * B + (69 / 100 : ℝ) *
    ((V - (83 / 50 : ℝ)) * B + V + 2 *
      ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)) * (V - 1) -
      ((7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H)))
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hc := (separation_holder_convex (by norm_num : (0 : ℝ) ≤ 7 / 20)).2 hx hy hu hv huv
  simp only [smul_eq_mul] at hc ⊢
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg hV hB) hH0)
  have hb := congrArg (fun q : ℝ => q * (Q - V * B * (1 - H))) huv
  dsimp only [B, Q] at hm hb
  dsimp only [separationOppositeLargePolynomial]
  nlinarith only [hm, hb]

theorem separation_opposite_large_V_concave (t H : ℝ) :
    ConcaveOn ℝ univ (fun V =>
      separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  have he : separationOppositeLargePolynomial t (u * x + v * y)
      (separationHolderU0 t (7 / 20 : ℝ)) H =
      u * separationOppositeLargePolynomial t x (separationHolderU0 t (7 / 20 : ℝ)) H +
      v * separationOppositeLargePolynomial t y (separationHolderU0 t (7 / 20 : ℝ)) H +
      (1 - u - v) * separationOppositeLargePolynomial t 0 (separationHolderU0 t (7 / 20 : ℝ)) H := by
    unfold separationOppositeLargePolynomial
    ring
  rw [he]
  have he0 : 1 - u - v = 0 := by linarith only [huv]
  rw [he0, zero_mul, add_zero]

end HlawkaSchatten.AboveExponent.UpperRay
