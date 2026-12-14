/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import HlawkaSchatten.ScalarBregman
public import HlawkaSchatten.DiagonalConstruction.CyclicWitness

/-!
# The exact cyclic cost

The cost is a smooth extension of the cyclic gap per input. Its actual
gap, nonnegative and zero statements here retain the full closed cyclic interval.
No global Hlawka inequality or branch choice is assumed.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

noncomputable def cyclicCostPerInput (p ell t : ℝ) : ℝ :=
  (2 - ell) * cyclicA p t + ell * (3 : ℝ) ^ (1 / p) * (2 - t) / 3 - cyclicB p t

noncomputable def cyclicCostSlope (p ell t : ℝ) : ℝ :=
  (2 - ell) * t ^ (p - 1) / cyclicA p t ^ (p - 1) -
    ell * (3 : ℝ) ^ (1 / p) / 3 +
      2 * powerGradient p (1 - t) / cyclicB p t ^ (p - 1)

noncomputable def cyclicCostCurvature (p ell t : ℝ) : ℝ :=
  (p - 1) * (2 * (2 - ell) * t ^ (p - 2) / cyclicA p t ^ (2 * p - 1) -
    2 * (2 : ℝ) ^ p * |1 - t| ^ (p - 2) / cyclicB p t ^ (2 * p - 1))

theorem cyclicCostPerInput_eq_gaps {p t : ℝ} (hp : 2 < p)
    (ell : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    cyclicCostPerInput p ell t =
      (pairGapSum (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) -
        ell * tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t)) / 3 := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  rw [cyclic_pairGapSum ht0, cyclic_tripleGap hp0 ht0,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  unfold cyclicCostPerInput
  ring

theorem cyclicCostPerInput_nonneg {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    0 ≤ cyclicCostPerInput p (1 / cyclicConstant p) t := by
  have hp1 : 1 < p := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hK : 0 < cyclicConstant p := zero_lt_one.trans_le (one_le_cyclicConstant hp1)
  have hl : 0 < 1 / cyclicConstant p := one_div_pos.mpr hK
  have hLK : (1 / cyclicConstant p) * cyclicConstant p = 1 := one_div_mul_cancel hK.ne'
  have hq := cyclicRatio_le_constant hp1 ht
  have hd := cyclic_denominator_pos hp1 ht0
  have hn := (div_le_iff₀ hd).mp hq
  have hm := mul_le_mul_of_nonneg_left hn hl.le
  rw [← mul_assoc, hLK, one_mul,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at hm
  unfold cyclicCostPerInput
  nlinarith only [hm]

theorem cyclicCostPerInput_eq_zero_of_maximizer {p t : ℝ} (hp : 2 < p)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2)
    (hmax : cyclicRatio p t = cyclicConstant p) :
    cyclicCostPerInput p (1 / cyclicConstant p) t = 0 := by
  have hp1 : 1 < p := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hK : 0 < cyclicConstant p := zero_lt_one.trans_le (one_le_cyclicConstant hp1)
  have hLK : (1 / cyclicConstant p) * cyclicConstant p = 1 := one_div_mul_cancel hK.ne'
  have hn := (div_eq_iff (cyclic_denominator_pos hp1 ht0).ne').mp hmax
  have hm : (1 / cyclicConstant p) *
      (3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * |2 - t|) =
        6 * cyclicA p t - 3 * cyclicB p t := by
    rw [hn, ← mul_assoc, hLK, one_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hm
  unfold cyclicCostPerInput
  nlinarith only [hm]

end HlawkaSchatten.AboveExponent
