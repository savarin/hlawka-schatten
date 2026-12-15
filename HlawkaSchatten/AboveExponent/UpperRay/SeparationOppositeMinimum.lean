/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeScalar
/-! # The original opposite large-V lower bound, minimized over every real mass -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def separationOppositeLower (t V n H : ℝ) : ℝ :=
  let D := (7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H)
  let E := (447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)
  let sig := (361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)
  t * max (D + E * n) (V + 2 * sig * (V - 1) - 2 * (1 - sig) * n) +
    (1 - t) * ((57 / 100 : ℝ) + (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ)))

/-- The two slopes straddle zero; no boundary-minimizer or physical-mass premise is used. -/
theorem separation_opposite_global_minimum {t V n H : ℝ}
    (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    separationOppositeLargePolynomial t V 0 H +
      V * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H) +
        2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))) * (1 - H) ≤
      (((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)) +
        2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))) *
          separationOppositeLower t V n H := by
  let D := (7 / 5 : ℝ) + (57 / 500 : ℝ) * (1 - H)
  let E := (447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)
  let sig := (361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)
  let B := E + 2 * (1 - sig)
  let N := V + 2 * sig * (V - 1) - D
  let Q := t * (D * B + E * N) + (1 - t) *
    ((57 / 100 : ℝ) * B + (69 / 100 : ℝ) * ((V - (83 / 50 : ℝ)) * B + N))
  have hB : 0 ≤ B := by dsimp only [B, E, sig]; linarith only [hH0]
  have ht : 0 ≤ t := by linarith only [ht0]
  have hs1 : 0 ≤ t * E + (1 - t) * (69 / 100 : ℝ) := by
    have hE : 0 ≤ E := by dsimp only [E]; linarith only [hH1]
    exact add_nonneg (mul_nonneg ht hE) (mul_nonneg (sub_nonneg.mpr ht1) (by norm_num))
  have hs2 : -2 * t * (1 - sig) + (1 - t) * (69 / 100 : ℝ) ≤ 0 := by
    have hm := mul_nonneg ht hH0
    dsimp only [sig]
    nlinarith only [ht0, ht1, hH0, hH1, hm]
  have heQ : separationOppositeLargePolynomial t V 0 H +
      V * ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H) +
        2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))) * (1 - H) = Q := by
    dsimp only [Q, D, E, sig, B, N, separationOppositeLargePolynomial]
    ring
  rw [heQ]
  change Q ≤ B * separationOppositeLower t V n H
  by_cases hn : N ≤ B * n
  · have hm := mul_nonneg (sub_nonneg.mpr hn) hs1
    have hmax := mul_le_mul_of_nonneg_left
      (le_max_left (D + E * n) (V + 2 * sig * (V - 1) - 2 * (1 - sig) * n)) ht
    have hid : B * (t * (D + E * n) + (1 - t) *
        ((57 / 100 : ℝ) + (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ)))) - Q =
        (B * n - N) * (t * E + (1 - t) * (69 / 100 : ℝ)) := by
      dsimp only [Q, N, B]
      ring
    have hmono := mul_le_mul_of_nonneg_left
      (add_le_add_right hmax ((1 - t) * ((57 / 100 : ℝ) +
        (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ))))) hB
    have hmono' : B * (t * (D + E * n) + (1 - t) *
        ((57 / 100 : ℝ) + (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ)))) ≤
        B * separationOppositeLower t V n H := by
      simpa only [separationOppositeLower, D, E, sig, add_comm] using hmono
    linarith only [hm, hid, hmono']
  · have hm := mul_nonneg_of_nonpos_of_nonpos (by linarith only [hn] : B * n - N ≤ 0) hs2
    have hmax := mul_le_mul_of_nonneg_left
      (le_max_right (D + E * n) (V + 2 * sig * (V - 1) - 2 * (1 - sig) * n)) ht
    have hid : B * (t * (V + 2 * sig * (V - 1) - 2 * (1 - sig) * n) + (1 - t) *
        ((57 / 100 : ℝ) + (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ)))) - Q =
        (B * n - N) * (-2 * t * (1 - sig) + (1 - t) * (69 / 100 : ℝ)) := by
      dsimp only [Q, N, B]
      ring
    have hmono := mul_le_mul_of_nonneg_left
      (add_le_add_right hmax ((1 - t) * ((57 / 100 : ℝ) +
        (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ))))) hB
    have hmono' : B * (t * (V + 2 * sig * (V - 1) - 2 * (1 - sig) * n) + (1 - t) *
        ((57 / 100 : ℝ) + (69 / 100 : ℝ) * (V + n - (83 / 50 : ℝ)))) ≤
        B * separationOppositeLower t V n H := by
      simpa only [separationOppositeLower, D, E, sig, add_comm] using hmono
    linarith only [hm, hid, hmono']

theorem separation_opposite_large_lower_strict {t V n H : ℝ}
    (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1)
    (hV0 : (27 / 20 : ℝ) ≤ V) (hV1 : V ≤ 2) :
    V * (1 - H + H * separationHolderU0 t (7 / 20 : ℝ)) < separationOppositeLower t V n H := by
  have hg := separation_opposite_large_positive hH0 hH1 ht0 ht1 hV0 hV1
  have hm := separation_opposite_global_minimum (n := n) (V := V) ht0 ht1 hH0 hH1
  let B := ((447 / 500 : ℝ) + (2 / 25 : ℝ) * (1 - H)) +
    2 * (1 - ((361 / 1000 : ℝ) + (43 / 100 : ℝ) * (1 - H)))
  have hB : 0 < B := by dsimp only [B]; linarith only [hH0]
  have he : separationOppositeLargePolynomial t V (separationHolderU0 t (7 / 20 : ℝ)) H =
      separationOppositeLargePolynomial t V 0 H + V * B * (1 - H) -
        B * (V * (1 - H + H * separationHolderU0 t (7 / 20 : ℝ))) := by
    dsimp only [separationOppositeLargePolynomial, B]
    ring
  rw [he] at hg
  change separationOppositeLargePolynomial t V 0 H + V * B * (1 - H) ≤
    B * separationOppositeLower t V n H at hm
  by_contra h
  have hprod := mul_nonneg hB.le (sub_nonneg.mpr (le_of_not_gt h))
  nlinarith only [hg, hm, hprod]

end HlawkaSchatten.AboveExponent.UpperRay
