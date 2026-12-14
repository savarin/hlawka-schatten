/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.SharpReciprocalHalf
public import HlawkaSchatten.AboveExponent.Reduction.TrialCurve
public import HlawkaSchatten.AboveExponent.Calculus.EntropyDriftBounds

/-!
# Actual reciprocal caps and the original low straight line

The initial slope and the paid reciprocal curve give the original
line on the whole low interval. No cyclic localization is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem quadratic_nonneg_between {A B C lo hi x : ℝ} (hA : A ≤ 0)
    (hwidth : lo < hi) (hx : x ∈ Set.Icc lo hi)
    (hlo : 0 ≤ A * lo ^ 2 + B * lo + C) (hhi : 0 ≤ A * hi ^ 2 + B * hi + C) :
    0 ≤ A * x ^ 2 + B * x + C := by
  have hfirst := mul_nonneg (sub_nonneg.mpr hx.2) hlo
  have hlast := mul_nonneg (sub_nonneg.mpr hx.1) hhi
  have hmiddle := mul_nonneg (mul_nonneg (neg_nonneg.mpr hA) (sub_pos.mpr hwidth).le)
    (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  have hid : (hi - lo) * (A * x ^ 2 + B * x + C) =
      (hi - x) * (A * lo ^ 2 + B * lo + C) +
      (x - lo) * (A * hi ^ 2 + B * hi + C) + (-A) * (hi - lo) * (x - lo) * (hi - x) := by ring
  have hscaled : 0 ≤ (hi - lo) * (A * x ^ 2 + B * x + C) := by
    rw [hid]
    nlinarith only [hfirst, hlast, hmiddle]
  exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hwidth)).mp hscaled

private theorem low_curve_line {p : ℝ} (hlo : (14 / 5 : ℝ) ≤ p) (hhi : p ≤ 3) :
    actualReciprocalUpperCurve p ≤ 1 - (57 / 200 : ℝ) * (p - 271 / 100) := by
  let s := p - 1
  have hs : 0 < s := by dsimp only [s]; linarith only [hlo]
  have hslo : (9 / 5 : ℝ) ≤ s := by dsimp only [s]; linarith only [hlo]
  have hshi : s ≤ 2 := by dsimp only [s]; linarith only [hhi]
  have hbranch : p - 1 ≤ (11 / 5 : ℝ) := by linarith only [hhi]
  by_cases hfirst : p - 1 ≤ 19 / 10
  · have hq := quadratic_nonneg_between (A := -(57 / 200 : ℝ))
      (B := 1 + (57 / 200 : ℝ) * (171 / 100) - 25729 / 57500) (C := -(435461 / 460000 : ℝ))
      (by norm_num) (by norm_num : (9 / 5 : ℝ) < 19 / 10)
      ⟨hslo, hfirst⟩ (by norm_num) (by norm_num)
    rw [actualReciprocalUpperCurve, ite_eq_left hfirst]
    have he : reciprocalCurveAffine (41 / 24) (19 / 10) (626 / 625) (9457 / 10000) p =
        (25729 / 57500 : ℝ) + (435461 / 460000) / s := by
      dsimp only [reciprocalCurveAffine, s]
      norm_num
      ring
    rw [he]
    have hh : (435461 / 460000 : ℝ) / s ≤
        1 - (57 / 200 : ℝ) * (p - 271 / 100) - 25729 / 57500 := by
      apply (div_le_iff₀ hs).mpr
      dsimp only [s] at hq ⊢
      nlinarith only [hq]
    linarith only [hh]
  · have hq := quadratic_nonneg_between (A := -(57 / 200 : ℝ))
      (B := 1 + (57 / 200 : ℝ) * (171 / 100) - 10111 / 30000) (C := -(17347 / 15000 : ℝ))
      (by norm_num) (by norm_num : (19 / 10 : ℝ) < 2)
      ⟨(lt_of_not_ge hfirst).le, hshi⟩ (by norm_num) (by norm_num)
    rw [actualReciprocalUpperCurve, ite_eq_right hfirst, ite_eq_left hbranch]
    have he : reciprocalCurveAffine (19 / 10) (11 / 5) (9457 / 10000) (8627 / 10000) p =
        (10111 / 30000 : ℝ) + (17347 / 15000) / s := by
      dsimp only [reciprocalCurveAffine, s]
      norm_num
      ring
    rw [he]
    have hh : (17347 / 15000 : ℝ) / s ≤
        1 - (57 / 200 : ℝ) * (p - 271 / 100) - 10111 / 30000 := by
      apply (div_le_iff₀ hs).mpr
      dsimp only [s] at hq ⊢
      nlinarith only [hq]
    linarith only [hh]

/-- The original low straight line bounds the actual attained reciprocal on the entire original interval. -/
theorem sharpReciprocal_low_line {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    sharpReciprocal p ≤ 1 - (57 / 200 : ℝ) * (p - 271 / 100) := by
  by_cases hsmall : p ≤ 14 / 5
  · by_cases hp271 : p ≤ 271 / 100
    · have h := (sharpReciprocal_pos_and_lt_one hp).2
      nlinarith only [h, hp271]
    · have ha : 0 < criticalExponent := by linarith only [two_lt_criticalExponent]
      have hp0 : 0 < p := ha.trans hp
      have hcrit := criticalExponent_mem_drift_interval.2
      have hinv : 1 / (271 / 100 : ℝ) ≤ 1 / criticalExponent :=
        one_div_le_one_div_of_le ha hcrit.le
      have hpm := mul_le_mul_of_nonneg_left hinv hp0.le
      have hcoef : (57 / 200 : ℝ) * p ≤ (549 / 250 : ℝ) / (271 / 100 : ℝ) := by
        nlinarith only [hsmall]
      have hmul := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr (le_of_not_ge hp271))
      have hid : p * (1 / criticalExponent - 1 / p) = p * (1 / criticalExponent) - 1 := by
        field_simp [hp0.ne']
      have hlinear : (57 / 200 : ℝ) * (p - 271 / 100) ≤
          (549 / 250 : ℝ) * (1 / criticalExponent - 1 / p) := by
        apply (mul_le_mul_iff_left₀ hp0).mp
        nlinarith only [hpm, hmul, hid]
      have hslope := sharpReciprocal_initial_slope_strict hp
      linarith only [hlinear, hslope]
  · exact (sharpReciprocal_le_upperCurve hp (by linarith only [hp3])).trans
      (low_curve_line (le_of_not_ge hsmall) hp3)

/-- Original low total-entry cap and angular excess coefficient at the actual reciprocal. -/
theorem sharpReciprocal_low_caps {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    (1 / 2 : ℝ) < sharpReciprocal p ∧ 1 / sharpReciprocal p ≤ 2 ∧
      0 ≤ (p - 1) * (1 - sharpReciprocal p) ∧ (p - 1) * (1 - sharpReciprocal p) ≤ 2 := by
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hh := sharpReciprocal_gt_half hp hp3
  have hs : 0 ≤ p - 1 := by linarith only [two_lt_criticalExponent, hp]
  refine ⟨hh, ?_, mul_nonneg hs (sub_pos.mpr hl.2).le, ?_⟩
  · exact (div_le_iff₀ hl.1).mpr (by linarith only [hh])
  · have hmul := mul_le_mul_of_nonneg_left (sub_le_self 1 hl.1.le) hs
    nlinarith only [hmul, hp3]

end HlawkaSchatten.AboveExponent
