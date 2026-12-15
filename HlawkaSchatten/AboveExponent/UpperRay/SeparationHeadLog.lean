/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeadFrame
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # Whole-ray monotonicity of the original Q4 head-power lower bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def separationHeadLog (p : ℝ) : ℝ :=
  (1 - 1 / p) * Real.log (1 - 2 * (69 / 100 : ℝ) ^ p)

theorem separation_head_base_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    0 < 1 - 2 * (69 / 100 : ℝ) ^ p := by
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 69 / 100)
    (by norm_num : (69 / 100 : ℝ) ≤ 1) (by linarith only [hp] : (2 : ℝ) ≤ p)
  norm_num [Real.rpow_natCast] at h
  linarith only [h]

theorem separation_head_log_hasDerivAt_pos {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt separationHeadLog r p ∧ 0 < r := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  let x := 2 * (69 / 100 : ℝ) ^ p
  let B := 1 - x
  have hx : 0 < x := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hB : 0 < B := separation_head_base_pos hp
  have hu := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 69 / 100) p).hasDerivAt
  have hb := (hasDerivAt_const p (1 : ℝ)).sub (hu.const_mul 2)
  have hi := (hasDerivAt_const p (1 : ℝ)).sub
    ((hasDerivAt_const p (1 : ℝ)).div (hasDerivAt_id p) hp0.ne')
  let r := Real.log B / p ^ 2 - (1 - 1 / p) * x * Real.log (69 / 100 : ℝ) / B
  have hd : HasDerivAt separationHeadLog r p := by
    have hraw := hi.mul (hb.log hB.ne')
    convert! hraw using 1 <;>
      (try simp only [separationHeadLog, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
        id_eq, zero_mul, mul_zero, one_mul, zero_sub, sub_zero])
    dsimp only [r, B, x]
    field_simp [hp0.ne', hB.ne']
    <;> ring
  have hclear : r * (p ^ 2 * B) = B * Real.log B - p * (p - 1) * x * Real.log (69 / 100 : ℝ) := by
    dsimp only [r]
    field_simp [hp0.ne', hB.ne']
    <;> ring
  have hlow := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hB) hB.le
  have he : B * (1 - B⁻¹) = B - 1 := by field_simp
  rw [he] at hlow
  have hlog : Real.log (69 / 100 : ℝ) ≤ -(31 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 69 / 100)
    linarith only [h]
  have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg (mul_pos hp0 hs0).le hx.le)
  have hcoef : 0 < (31 / 100 : ℝ) * (p * (p - 1)) - 1 := by
    nlinarith only [hp, sq_nonneg (p - (17 / 4 : ℝ))]
  have hwin := mul_pos hx hcoef
  have hBx : B = 1 - x := rfl
  have hnum : 0 < B * Real.log B - p * (p - 1) * x * Real.log (69 / 100 : ℝ) := by
    nlinarith only [hlow, hm, hwin, hBx]
  refine ⟨r, hd, ?_⟩
  by_contra hn
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
    (mul_nonneg (sq_nonneg p) hB.le)
  nlinarith only [hclear, hnum, hnonpos]

theorem separation_head_log_monotone : MonotoneOn separationHeadLog (Ici (17 / 4 : ℝ)) := by
  apply (strictMonoOn_of_deriv_pos (convex_Ici (17 / 4 : ℝ)) ?_ ?_).monotoneOn
  · intro p hp
    obtain ⟨r, hd, hr⟩ := separation_head_log_hasDerivAt_pos hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, hr⟩ := separation_head_log_hasDerivAt_pos (interior_subset hp)
    rwa [hd.deriv]

end HlawkaSchatten.AboveExponent.UpperRay
