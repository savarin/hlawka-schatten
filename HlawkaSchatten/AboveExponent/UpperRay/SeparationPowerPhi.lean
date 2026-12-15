/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderLowerV2
public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
/-! # Original Q4 same-sign tangent, exact endpoint f bounds and full f concavity -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Checks Set

noncomputable def separationPowerPhi (W : ℝ) : ℝ := (127 / 100 : ℝ) * (W - 1) - (81 / 5000 : ℝ)
noncomputable def separationF (t : ℝ) : ℝ := (1 - t ^ (13 / 4 : ℝ)) / (13 / 4 : ℝ)

/-- The original completed-square tangent, including 0<=W<=1 and the equality W=1. -/
theorem separation_power_phi {s W : ℝ} (hs : (13 / 4 : ℝ) ≤ s) (hW : 0 ≤ W) :
    separationPowerPhi W ≤ (W ^ s - 1) / s := by
  have hs0 : 0 < s := by linarith only [hs]
  apply (le_div_iff₀ hs0).mpr
  by_cases hW1 : W ≤ 1
  · have ht := rpow_positive_tangent (by linarith only [hs] : (1 : ℝ) ≤ s) hW
      (by norm_num : (0 : ℝ) < 1)
    norm_num at ht
    have hp : separationPowerPhi W ≤ W - 1 := by
      unfold separationPowerPhi
      linarith only [hW1]
    have hm := mul_le_mul_of_nonneg_left hp hs0.le
    nlinarith only [ht, hm]
  · have hw1 : 1 ≤ W := le_of_not_ge hW1
    have hrem := powerRemainder_weighted_lower (by linarith only [hs] : (3 : ℝ) ≤ s) hW
      (by norm_num : (0 : ℝ) < 1)
    have hpow : 1 ≤ ((W + 2) / 3) ^ (s - 2) :=
      Real.one_le_rpow (by linarith only [hw1]) (by linarith only [hs])
    have hm := mul_nonneg (show 0 ≤ (s - 1) / 2 by linarith only [hs]) (sub_nonneg.mpr hpow)
    have hr : (9 / 8 : ℝ) ≤ powerRemainder s W 1 := by
      norm_num at hrem
      nlinarith only [hrem, hm, hs]
    have ht := abs_rpow_eq_linear_add_powerRemainder (by linarith only [hs] : (2 : ℝ) < s) W 1
    rw [abs_of_nonneg hW, abs_one, Real.one_rpow, Real.one_rpow] at ht
    have hmul := mul_le_mul_of_nonneg_right hr (mul_nonneg hs0.le (sq_nonneg (W - 1)))
    have hphi : separationPowerPhi W ≤ (W - 1) + (9 / 8 : ℝ) * (W - 1) ^ 2 := by
      unfold separationPowerPhi
      nlinarith only [sq_nonneg (W - 1 - (3 / 25 : ℝ))]
    have hscaled := mul_le_mul_of_nonneg_left hphi hs0.le
    nlinarith only [ht, hmul, hscaled]

/-- The original f at s0 bounds the actual tangent loss for EVERY larger exponent. -/
theorem separation_f_exponent {s t : ℝ} (hs : (13 / 4 : ℝ) ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((13 / 4 : ℝ) / s) * separationF t ≤ (1 - t ^ s) / s := by
  have hs0 : 0 < s := by linarith only [hs]
  have hp : t ^ s ≤ t ^ (13 / 4 : ℝ) := by
    by_cases ht : t = 0
    · rw [ht, Real.zero_rpow hs0.ne', Real.zero_rpow (by norm_num : (13 / 4 : ℝ) ≠ 0)]
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ht0 (Ne.symm ht)) ht1 hs
  unfold separationF
  apply (le_div_iff₀ hs0).mpr
  have he : (((13 / 4 : ℝ) / s) * ((1 - t ^ (13 / 4 : ℝ)) / (13 / 4 : ℝ))) * s =
      1 - t ^ (13 / 4 : ℝ) := by field_simp
  rw [he]
  linarith only [hp]

theorem separation_f_concave : ConcaveOn ℝ (Ici 0) separationF := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 13 / 4)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  unfold separationF
  nlinarith only [hc, hab]

theorem separation_f_left : (43 / 200 : ℝ) ≤ separationF (69 / 100 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 69) (b := 100) (c := 241) (d := 800) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (241 / 800 : ℝ) := by convert! h using 1
  unfold separationF
  linarith only [hp]

theorem separation_f_right : (93 / 1000 : ℝ) ≤ separationF ((69 / 100 : ℝ) * (1 + (37 / 125 : ℝ))) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 5589) (b := 6250) (c := 2791) (d := 4000) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp : ((69 / 100 : ℝ) * (1 + (37 / 125 : ℝ))) ^ (13 / 4 : ℝ) ≤ (2791 / 4000 : ℝ) := by
    convert! h using 1 <;> norm_num
  unfold separationF
  linarith only [hp]

theorem separation_f_middle {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (43 / 200 : ℝ) - (61 / 500 : ℝ) * h ≤
      separationF ((69 / 100 : ℝ) * (1 + (37 / 125 : ℝ) * h)) := by
  have hc := separation_f_concave.2 (by norm_num : (0 : ℝ) ≤ 69 / 100)
    (by norm_num : (0 : ℝ) ≤ (69 / 100 : ℝ) * (1 + (37 / 125 : ℝ)))
    (sub_nonneg.mpr hh1) hh0 (by ring : (1 - h) + h = 1)
  simp only [smul_eq_mul] at hc
  have he : (1 - h) * (69 / 100 : ℝ) + h * ((69 / 100 : ℝ) * (1 + (37 / 125 : ℝ))) =
      (69 / 100 : ℝ) * (1 + (37 / 125 : ℝ) * h) := by ring
  rw [he] at hc
  have hl := mul_le_mul_of_nonneg_left separation_f_left (sub_nonneg.mpr hh1)
  have hr := mul_le_mul_of_nonneg_left separation_f_right hh0
  nlinarith only [hc, hl, hr]

end HlawkaSchatten.AboveExponent.UpperRay
