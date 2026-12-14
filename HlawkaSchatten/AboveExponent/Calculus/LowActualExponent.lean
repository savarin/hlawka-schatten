/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.LowReciprocalBounds

/-!
# Actual exponent and original low trial line

The actual reciprocal exponent belongs to the original closed two-knot
interval. All angular penalty coefficients retain their affine form.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

noncomputable def lowTrialLine (t : ℝ) : ℝ := (29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t

/-- Every actual low exponent lies in the entire original closed reciprocal-exponent interval. -/
theorem actual_low_t_mem {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    1 / (p - 1) ∈ Set.Icc (1 / 2 : ℝ) (10 / 17 : ℝ) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hlo : (17 / 10 : ℝ) < p - 1 := by
    linarith only [criticalExponent_mem_drift_interval.1, hp]
  constructor
  · apply (le_div_iff₀ hs).mpr
    nlinarith only [hp3]
  · apply (div_le_iff₀ hs).mpr
    nlinarith only [hlo]

/-- The original trial line is at least the SAME actual attained reciprocal, without cyclic localization. -/
theorem sharpReciprocal_le_lowTrialLine {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    sharpReciprocal p ≤ lowTrialLine (1 / (p - 1)) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hid : lowTrialLine (1 / (p - 1)) = 1 - (57 / 200 : ℝ) * (p - 271 / 100) := by
    unfold lowTrialLine
    field_simp [hs.ne']
    <;> ring
  rw [hid]
  exact sharpReciprocal_low_line hp hp3

/-- Both original angular penalty factors are exactly affine in the reciprocal exponent. -/
theorem lowTrialLine_affine_budgets {t : ℝ} (ht : 0 < t) :
    t * lowTrialLine t = (29747 / 20000 : ℝ) * t - 57 / 200 ∧
      t * (2 - lowTrialLine t) = (10253 / 20000 : ℝ) * t + 57 / 200 := by
  constructor <;> unfold lowTrialLine <;> field_simp [ht.ne'] <;> ring

/-- The two original closed knots have exactly their original trial-line values. -/
theorem lowTrialLine_knots :
    lowTrialLine (10 / 17 : ℝ) = (20057 / 20000 : ℝ) ∧
      lowTrialLine (1 / 2 : ℝ) = (18347 / 20000 : ℝ) := by
  norm_num [lowTrialLine]

end HlawkaSchatten.AboveExponent
