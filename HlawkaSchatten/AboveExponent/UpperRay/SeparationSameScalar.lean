/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameEndpoints
/-! # Original Q4 same-sign comparison on the ENTIRE h,n,t domain -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def separationSameFloor (n : ℝ) : ℝ :=
  if n ≤ (47 / 100 : ℝ) then (57 / 100 : ℝ)
  else (57 / 100 : ℝ) + (39 / 53 : ℝ) * (n - (47 / 100 : ℝ))

/-- Exact n/floor affinity, independent of any denominator or physical premise. -/
theorem separation_same_gap_affine_n {u v : ℝ} (huv : u + v = 1)
    (h n0 n1 f0 f1 t C : ℝ) :
    separationSameGap h (u * n0 + v * n1) (u * f0 + v * f1) t C =
      u * separationSameGap h n0 f0 t C + v * separationSameGap h n1 f1 t C := by
  have he : separationSameGap h (u * n0 + v * n1) (u * f0 + v * f1) t C =
      u * separationSameGap h n0 f0 t C + v * separationSameGap h n1 f1 t C +
        (1 - u - v) * separationSameGap h 0 0 t C := by
    unfold separationSameGap
    ring
  rw [he]
  have hz : 1 - u - v = 0 := by linarith only [huv]
  rw [hz, zero_mul, add_zero]

private theorem positive_mix {u v A B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : 0 < A) (hB : 0 < B) : 0 < u * A + v * B := by
  by_cases hu0 : u = 0
  · have hv1 : v = 1 := by linarith only [huv, hu0]
    simpa only [hu0, hv1, zero_mul, zero_add, one_mul] using hB
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm hu0)) hA)
      (mul_nonneg hv hB.le)

/-- All THREE original n points and BOTH original C branches cover the WHOLE closed scalar domain. -/
theorem separation_same_gap_positive {h n t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hn0 : (21 / 100 : ℝ) ≤ n) (hn1 : n ≤ 1) (ht0 : (69 / 100 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < separationSameGap h n (separationSameFloor n) t
      (min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)) := by
  let C := min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * h)
  have h0 := separation_same_gap_n_endpoint_0 hh0 hh1 ht0 ht1
  have h1 := separation_same_gap_n_endpoint_1 hh0 hh1 ht0 ht1
  have h2 : 0 < separationSameGap h 1 (24 / 25 : ℝ) t C := by
    simpa only [div_one] using separation_same_gap_n_endpoint_2 hh0 hh1 ht0 ht1
  by_cases hn : n ≤ (47 / 100 : ℝ)
  · let u := ((47 / 100 : ℝ) - n) / (13 / 50 : ℝ)
    let v := (n - (21 / 100 : ℝ)) / (13 / 50 : ℝ)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hn) (by norm_num)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hn0) (by norm_num)
    have huv : u + v = 1 := by dsimp only [u, v]; ring
    have hnEq : u * (21 / 100 : ℝ) + v * (47 / 100 : ℝ) = n := by dsimp only [u, v]; ring
    have hfEq : u * (57 / 100 : ℝ) + v * (57 / 100 : ℝ) = (57 / 100 : ℝ) := by
      nlinarith only [huv]
    have he := separation_same_gap_affine_n huv h (21 / 100 : ℝ) (47 / 100 : ℝ)
      (57 / 100 : ℝ) (57 / 100 : ℝ) t C
    rw [hnEq, hfEq] at he
    simp only [separationSameFloor, if_pos hn]
    rw [he]
    exact positive_mix hu hv huv h0 h1
  · let u := (1 - n) / (53 / 100 : ℝ)
    let v := (n - (47 / 100 : ℝ)) / (53 / 100 : ℝ)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hn1) (by norm_num)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (by norm_num)
    have huv : u + v = 1 := by dsimp only [u, v]; ring
    have hnEq : u * (47 / 100 : ℝ) + v * 1 = n := by dsimp only [u, v]; ring
    have hfEq : u * (57 / 100 : ℝ) + v * (24 / 25 : ℝ) =
        (57 / 100 : ℝ) + (39 / 53 : ℝ) * (n - (47 / 100 : ℝ)) := by dsimp only [u, v]; ring
    have he := separation_same_gap_affine_n huv h (47 / 100 : ℝ) 1
      (57 / 100 : ℝ) (24 / 25 : ℝ) t C
    rw [hnEq, hfEq] at he
    simp only [separationSameFloor, if_neg hn]
    rw [he]
    exact positive_mix hu hv huv h1 h2

end HlawkaSchatten.AboveExponent.UpperRay
