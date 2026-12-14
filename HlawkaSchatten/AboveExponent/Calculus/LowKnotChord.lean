/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Original low reciprocal chord reserve

The original 0.0036 reserve pays the reciprocal-variable chord error
of exactly the original affine trial line. No interval mesh is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original trial line lies below its original two-knot chord plus the original epsilon. -/
theorem low_trial_line_chord_error {t : ℝ} (ht : 0 < t) :
    (29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t ≤
      (8657 / 20000 : ℝ) + (969 / 1000 : ℝ) * t + (9 / 2500 : ℝ) := by
  have hquad : 0 ≤ (969 / 1000 : ℝ) * t ^ 2 - (10509 / 10000 : ℝ) * t + (57 / 200 : ℝ) := by
    nlinarith only [sq_nonneg ((1938 / 1000 : ℝ) * t - (10509 / 10000 : ℝ))]
  have hdiv : (2109 / 2000 : ℝ) - (969 / 1000 : ℝ) * t - (9 / 2500 : ℝ) ≤
      (57 / 200 : ℝ) / t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith only [hquad]
  linarith only [hdiv]

/-- The original two low knot values have exactly the stated reciprocal-variable chord. -/
theorem low_trial_line_chord_identity {t a b : ℝ} (hab : a + b = 1)
    (ht : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ)) :
    a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ) =
      (8657 / 20000 : ℝ) + (969 / 1000 : ℝ) * t := by
  linarith only [hab, ht]

/-- Since the actual input sum is at least one, the SAME original epsilon pays the target chord. -/
theorem low_trial_target_chord {t a b S B : ℝ} (ht0 : 0 < t)
    (hab : a + b = 1) (ht : t = a * (10 / 17 : ℝ) + b * (1 / 2 : ℝ))
    (hS : 1 ≤ S) :
    a * (((2 - (20057 / 20000 : ℝ) - 9 / 2500) * S) + 20057 / 20000 + 9 / 2500 + B) +
      b * (((2 - (18347 / 20000 : ℝ) - 9 / 2500) * S) + 18347 / 20000 + 9 / 2500 + B) ≤
    (2 - ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t)) * S +
      ((29747 / 20000 : ℝ) - (57 / 200 : ℝ) / t) + B := by
  have hc := low_trial_line_chord_identity hab ht
  have he := low_trial_line_chord_error ht0
  have hpaid := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hS)
  have hchord : a * (((2 - (20057 / 20000 : ℝ) - 9 / 2500) * S) +
      20057 / 20000 + 9 / 2500 + B) +
      b * (((2 - (18347 / 20000 : ℝ) - 9 / 2500) * S) + 18347 / 20000 + 9 / 2500 + B) =
      (2 - (a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ)) - 9 / 2500) * S +
        (a * (20057 / 20000 : ℝ) + b * (18347 / 20000 : ℝ)) + 9 / 2500 + B := by
    have h := congrArg (fun x : ℝ => x * (2 * S - (9 / 2500 : ℝ) * S + 9 / 2500 + B)) hab
    nlinarith only [h]
  rw [hchord, hc]
  nlinarith only [hpaid]

end HlawkaSchatten.AboveExponent
