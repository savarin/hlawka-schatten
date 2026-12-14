/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairTwoEndpoints

/-! # The original angular square-over-distance envelope

The affine square is convex after division by its positive affine
distance bound. An exact quadratic identity supplies the whole interval.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- All real angular parameters are controlled by the two original angular endpoint quotients. -/
theorem largePair_angular_envelope {L0 U v κ η j Z : ℝ}
    (hU : 0 ≤ U) (hv : 0 ≤ v) (hκ : 1 ≤ κ) (hκsq : κ ^ 2 ≤ 2)
    (hη : 0 ≤ η) (hd : 0 < 1 - κ * v)
    (hj : -η ≤ j) (hf : 0 ≤ L0 - U * j)
    (hZlin : 1 - 2 * v * j + 2 * v ^ 2 ≤ Z) (hZd : (1 - κ * v) ^ 2 ≤ Z) :
    (L0 - U * j) ^ 2 ≤
      max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
        ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) * Z := by
  let K := max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
    ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2))
  have hd2 : 0 < (1 - κ * v) ^ 2 := sq_pos_of_pos hd
  have hga : 0 < 1 + 2 * η * v + 2 * v ^ 2 := by positivity
  have hK : 0 ≤ K := (div_nonneg (sq_nonneg _) hd2.le).trans (le_max_left _ _)
  have hleft : (L0 - U) ^ 2 ≤ K * (1 - κ * v) ^ 2 :=
    (div_le_iff₀ hd2).1 (le_max_left _ _)
  have hright : (L0 + η * U) ^ 2 ≤ K * (1 + 2 * η * v + 2 * v ^ 2) :=
    (div_le_iff₀ hga).1 (le_max_right _ _)
  by_cases hj1 : 1 ≤ j
  · have hfu : L0 - U * j ≤ L0 - U := by
      nlinarith only [mul_nonneg hU (sub_nonneg.mpr hj1)]
    have hsq := pow_le_pow_left₀ hf hfu 2
    exact (hsq.trans hleft).trans (mul_le_mul_of_nonneg_left hZd hK)
  · have hj1' : j ≤ 1 := (lt_of_not_ge hj1).le
    have hgb : (1 - κ * v) ^ 2 ≤ 1 - 2 * v + 2 * v ^ 2 := by
      have h1 := mul_nonneg (sub_nonneg.mpr hκ) hv
      have h2 := mul_nonneg (sub_nonneg.mpr hκsq) (sq_nonneg v)
      nlinarith only [h1, h2]
    have hleft' : (L0 - U) ^ 2 ≤ K * (1 - 2 * v + 2 * v ^ 2) :=
      hleft.trans (mul_le_mul_of_nonneg_left hgb hK)
    have h1 := mul_nonneg (sub_nonneg.mpr hj1') (sub_nonneg.mpr hright)
    have h2 := mul_nonneg (by linarith only [hj] : 0 ≤ j + η) (sub_nonneg.mpr hleft')
    have h3 := mul_nonneg (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hj1') (by linarith only [hj] : 0 ≤ j + η))
      (by linarith only [hη] : 0 ≤ 1 + η)) (sq_nonneg U)
    have he : (1 + η) * (K * (1 - 2 * v * j + 2 * v ^ 2) - (L0 - U * j) ^ 2) =
        (1 - j) * (K * (1 + 2 * η * v + 2 * v ^ 2) - (L0 + η * U) ^ 2) +
        (j + η) * (K * (1 - 2 * v + 2 * v ^ 2) - (L0 - U) ^ 2) +
        (1 - j) * (j + η) * (1 + η) * U ^ 2 := by ring
    have hpaid : (L0 - U * j) ^ 2 ≤ K * (1 - 2 * v * j + 2 * v ^ 2) := by
      have hh : 0 ≤ (1 + η) * (K * (1 - 2 * v * j + 2 * v ^ 2) - (L0 - U * j) ^ 2) := by
        rw [he]
        exact add_nonneg (add_nonneg h1 h2) h3
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith only [hη] : 0 < 1 + η))
    exact hpaid.trans (mul_le_mul_of_nonneg_left hZlin hK)

end HlawkaSchatten.AboveExponent
